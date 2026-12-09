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

/-!
# Rank-Three Quasi-Affine Generalized Dynkin Diagrams and Unconditional Root Orbits

This module develops the intrinsic structure of connected rank-three generalized Dynkin diagrams,
proves unconditional arithmeticity theorems (using standard Lean axioms alone, with zero external
pillars) for disconnected rank-two diagrams, rank-three Heckenberger simple chains ($A_3$ root
systems), and the four-chamber $D(2, 1; \alpha)$ Lie superalgebra Weyl-groupoid root system, and
establishes the rank-three quasi-affine chain/cycle gluing characterization over Heckenberger's
rank-two (Table 1) list.

## Main declarations

* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isConnected_mkChain3_iff`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isConnected_mkCycle3_of_ne_one`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.not_isIso_mkChain3_mkCycle3`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isConnected_fin3_iff_chain_or_cycle`:
  topological decomposition of connected rank-three generalized Dynkin diagrams into two-edge
  chains (`mkChain3`) and three-edge cycles (`mkCycle3`).
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isArithmetic_mkFin2_one_iff`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isArithmetic_of_isSimpleChain_three`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isArithmetic_simpleChainGDD_three`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isArithmetic_d21AlphaCycle`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isArithmetic_d21AlphaChain`:
  unconditional arithmeticity of disconnected rank-two diagrams ($4$ real roots), rank-three simple
  chains ($12$ real roots), and $D(2, 1; \alpha)$ cycles and chains ($14$ real roots).
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsTableA1GluedChain`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsTableA1GluedCycle`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.not_isTableA1GluedChain_and_cycle`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isConnected_of_tableA1Glued`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isTableA1GluedChain_and_cycle_drinfeldJimbo`:
  intrinsic Table-1 glued rank-three chain and cycle predicates, disjointness, connectivity, and
  unconditional Drinfeld–Jimbo witnesses.
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isQuasiAffine_mkChain3_iff_not_isArithmetic`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isQuasiAffine_mkCycle3_iff_not_isArithmetic`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isQuasiAffine_fin3_gluing_iff_not_isArithmetic`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isQuasiAffine_fin3_gluing_iff_not_rankThreeGDD`,
  and `simpleChainGDD_three_isConnected_and_isArithmetic`:
  explicit chain/cycle gluing characterizations of rank-three quasi-affine generalized Dynkin
  diagrams over Heckenberger's rank-two Table 1 and rank-three Table 2 lists, and unconditional
  base-case witnesses.

## References

* I. Heckenberger, *The Weyl-Brandt groupoid of a Nichols algebra of diagonal type*,
  Invent. Math. **164** (2006), 175–188.
* I. Heckenberger, *Rank 2 Nichols algebras with finite arithmetic root system*,
  Algebr. Represent. Theory **11** (2008), 115–132.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124.
-/

public section

open scoped Matrix

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

namespace GeneralizedDynkinDiagram

/-! ### 1. Connected rank-three graph decomposition into chains and cycles -/

section GraphTopology

variable {G : Type*} [CommGroup G]

private lemma fin2_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

@[simp]
theorem mkChain3_vertexLabel_zero (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).vertexLabel 0 = d₀ := by
  have h := congrArg (fun D ↦ D.vertexLabel 0) (mkChain3_omitVertex_two d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    mkFin2_vertexLabel_zero] at h

@[simp]
theorem mkChain3_vertexLabel_one (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).vertexLabel 1 = d₁ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkChain3_omitVertex_two d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 1 = 1 by decide,
    mkFin2_vertexLabel_one] at h

@[simp]
theorem mkChain3_vertexLabel_two (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).vertexLabel 2 = d₂ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkChain3_omitVertex_zero d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_vertexLabel, show (0 : Fin 3).succAbove 1 = 2 by decide,
    mkFin2_vertexLabel_one] at h

@[simp]
theorem mkChain3_edgeLabel_zero_one (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 0 1 = e₀₁ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkChain3_omitVertex_two d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_edgeLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, mkFin2_edgeLabel_zero_one] at h

@[simp]
theorem mkChain3_edgeLabel_one_zero (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 1 0 = e₀₁ := by
  rw [(mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel_symm, mkChain3_edgeLabel_zero_one]

@[simp]
theorem mkChain3_edgeLabel_one_two (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 1 2 = e₁₂ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkChain3_omitVertex_zero d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_edgeLabel, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

@[simp]
theorem mkChain3_edgeLabel_two_one (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 2 1 = e₁₂ := by
  rw [(mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel_symm, mkChain3_edgeLabel_one_two]

@[simp]
theorem mkChain3_edgeLabel_zero_two (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 0 2 = 1 := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkChain3_omitVertex_one d₀ e₀₁ d₁ e₁₂ d₂)
  rwa [omitVertex_edgeLabel, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

@[simp]
theorem mkChain3_edgeLabel_two_zero (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel 2 0 = 1 := by
  rw [(mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).edgeLabel_symm, mkChain3_edgeLabel_zero_two]

@[simp]
theorem mkCycle3_vertexLabel_zero (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).vertexLabel 0 = d₀ := by
  have h := congrArg (fun D ↦ D.vertexLabel 0) (mkCycle3_omitVertex_two d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    mkFin2_vertexLabel_zero] at h

@[simp]
theorem mkCycle3_vertexLabel_one (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).vertexLabel 1 = d₁ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkCycle3_omitVertex_two d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_vertexLabel, show (2 : Fin 3).succAbove 1 = 1 by decide,
    mkFin2_vertexLabel_one] at h

@[simp]
theorem mkCycle3_vertexLabel_two (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).vertexLabel 2 = d₂ := by
  have h := congrArg (fun D ↦ D.vertexLabel 1) (mkCycle3_omitVertex_zero d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_vertexLabel, show (0 : Fin 3).succAbove 1 = 2 by decide,
    mkFin2_vertexLabel_one] at h

@[simp]
theorem mkCycle3_edgeLabel_zero_one (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 0 1 = e₀₁ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkCycle3_omitVertex_two d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_edgeLabel, show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, mkFin2_edgeLabel_zero_one] at h

@[simp]
theorem mkCycle3_edgeLabel_one_zero (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 1 0 = e₀₁ := by
  rw [(mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel_symm, mkCycle3_edgeLabel_zero_one]

@[simp]
theorem mkCycle3_edgeLabel_one_two (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 1 2 = e₁₂ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkCycle3_omitVertex_zero d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_edgeLabel, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

@[simp]
theorem mkCycle3_edgeLabel_two_one (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 2 1 = e₁₂ := by
  rw [(mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel_symm, mkCycle3_edgeLabel_one_two]

@[simp]
theorem mkCycle3_edgeLabel_zero_two (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 0 2 = e₀₂ := by
  have h := congrArg (fun D ↦ D.edgeLabel 0 1) (mkCycle3_omitVertex_one d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)
  rwa [omitVertex_edgeLabel, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, mkFin2_edgeLabel_zero_one] at h

@[simp]
theorem mkCycle3_edgeLabel_two_zero (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel 2 0 = e₀₂ := by
  rw [(mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).edgeLabel_symm, mkCycle3_edgeLabel_zero_two]

theorem mkCycle3_one_eq_mkChain3 (d₀ d₁ d₂ e₀₁ e₁₂ : G) :
    mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ 1 = mkChain3 d₀ e₀₁ d₁ e₁₂ d₂ := by
  ext i j
  · rcases fin3_or i with rfl | rfl | rfl <;> simp
  · rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;> simp

private lemma not_connected_of_isolated {n : ℕ} {D : GeneralizedDynkinDiagram (Fin n) G}
    {u v : Fin n} (huv : u ≠ v) (hiso : ∀ w : Fin n, D.edgeLabel u w = 1) :
    ¬ D.IsConnected := by
  rw [isConnected_iff]
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ =>
    rw [graph_adj] at hadj
    exact hadj (hiso w)

private lemma connected_of_adj01_adj12 {D : GeneralizedDynkinDiagram (Fin 3) G}
    (h01 : D.edgeLabel 0 1 ≠ 1) (h12 : D.edgeLabel 1 2 ≠ 1) : D.IsConnected := by
  rw [isConnected_iff]
  have r01 : D.graph.Reachable 0 1 := SimpleGraph.Adj.reachable (by rwa [graph_adj])
  have r12 : D.graph.Reachable 1 2 := SimpleGraph.Adj.reachable (by rwa [graph_adj])
  refine ⟨fun i j ↦ ?_⟩
  rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact r01
  · exact r01.trans r12
  · exact r01.symm
  · exact SimpleGraph.Reachable.refl _
  · exact r12
  · exact (r01.trans r12).symm
  · exact r12.symm
  · exact SimpleGraph.Reachable.refl _

/-- A rank-three chain `mkChain3 d₀ e₀₁ d₁ e₁₂ d₂` is connected iff both consecutive edge labels
are distinct from `1`. -/
theorem isConnected_mkChain3_iff (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsConnected ↔ e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 := by
  constructor
  · intro hconn
    refine ⟨fun h01 ↦ ?_, fun h12 ↦ ?_⟩
    · subst h01
      refine not_connected_of_isolated (u := 0) (v := 1) (by decide) ?_ hconn
      intro w; rcases fin3_or w with rfl | rfl | rfl <;> simp
    · subst h12
      refine not_connected_of_isolated (u := 2) (v := 1) (by decide) ?_ hconn
      intro w; rcases fin3_or w with rfl | rfl | rfl <;> simp
  · rintro ⟨h01, h12⟩
    exact connected_of_adj01_adj12 (by simpa using h01) (by simpa using h12)

/-- Any rank-three cycle `mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂` with `e₀₁ ≠ 1` and `e₁₂ ≠ 1` (in
particular when all three edge labels are distinct from `1`) is connected. -/
theorem isConnected_mkCycle3_of_ne_one {d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G}
    (h01 : e₀₁ ≠ 1) (h12 : e₁₂ ≠ 1) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).IsConnected :=
  connected_of_adj01_adj12 (by simpa using h01) (by simpa using h12)

/-- No rank-three chain `mkChain3` is isomorphic to a non-degenerate three-edge cycle `mkCycle3`
with `f₀₁ ≠ 1`, `f₁₂ ≠ 1`, and `f₀₂ ≠ 1`. -/
theorem not_isIso_mkChain3_mkCycle3 {d₀ e₀₁ d₁ e₁₂ d₂ c₀ c₁ c₂ f₀₁ f₁₂ f₀₂ : G}
    (hf01 : f₀₁ ≠ 1) (hf12 : f₁₂ ≠ 1) (hf02 : f₀₂ ≠ 1) :
    ¬ (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsIso (mkCycle3 c₀ c₁ c₂ f₀₁ f₁₂ f₀₂) := by
  intro hiso
  rcases isIso_iff.mp hiso with ⟨e⟩
  have hne : e.equiv 0 ≠ e.equiv 2 := fun h ↦ absurd (e.equiv.injective h) (by decide)
  have hedge := e.edgeLabel_eq 0 2
  rw [mkChain3_edgeLabel_zero_two] at hedge
  rcases fin3_or (e.equiv 0) with hx | hx | hx <;>
    rcases fin3_or (e.equiv 2) with hy | hy | hy <;>
    rw [hx, hy] at hne hedge
  · exact hne rfl
  · exact hf01 (by simpa using hedge)
  · exact hf02 (by simpa using hedge)
  · exact hf01 (by simpa using hedge)
  · exact hne rfl
  · exact hf12 (by simpa using hedge)
  · exact hf02 (by simpa using hedge)
  · exact hf12 (by simpa using hedge)
  · exact hne rfl

/-- Exact topological decomposition of connected rank-three generalized Dynkin diagrams: `D` on
`Fin 3` is connected if and only if `D` is isomorphic either to a two-edge chain `mkChain3` or to a
three-edge cycle `mkCycle3`. -/
theorem isConnected_fin3_iff_chain_or_cycle (D : GeneralizedDynkinDiagram (Fin 3) G) :
    D.IsConnected ↔
      (∃ d₀ e₀₁ d₁ e₁₂ d₂ : G,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧ D.IsIso (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂)) ∨
      (∃ d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧ e₀₂ ≠ 1 ∧ D.IsIso (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)) := by
  constructor
  · intro hconn
    by_cases h01 : D.edgeLabel 0 1 = 1 <;>
      by_cases h12 : D.edgeLabel 1 2 = 1 <;>
      by_cases h02 : D.edgeLabel 0 2 = 1
    · exfalso
      refine not_connected_of_isolated (u := 0) (v := 1) (by decide) ?_ hconn
      intro w; rcases fin3_or w with rfl | rfl | rfl
      · exact D.edgeLabel_self 0
      · exact h01
      · exact h02
    · exfalso
      refine not_connected_of_isolated (u := 1) (v := 0) (by decide) ?_ hconn
      intro w; rcases fin3_or w with rfl | rfl | rfl
      · rw [D.edgeLabel_symm]; exact h01
      · exact D.edgeLabel_self 1
      · exact h12
    · exfalso
      refine not_connected_of_isolated (u := 0) (v := 1) (by decide) ?_ hconn
      intro w; rcases fin3_or w with rfl | rfl | rfl
      · exact D.edgeLabel_self 0
      · exact h01
      · exact h02
    · left
      have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      refine ⟨D.vertexLabel 0, D.edgeLabel 0 2, D.vertexLabel 2, D.edgeLabel 1 2, D.vertexLabel 1,
        h02, h12, isIso_iff.mpr ⟨Iso.mk (Equiv.swap 1 2) ?_ ?_⟩⟩
      · intro i; rcases fin3_or i with rfl | rfl | rfl <;> simp [hs0]
      · intro i j
        rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
          simp [hs0, h01, D.edgeLabel_symm 1 0, D.edgeLabel_symm 2 0, D.edgeLabel_symm 2 1]
    · exfalso
      refine not_connected_of_isolated (u := 2) (v := 0) (by decide) ?_ hconn
      intro w; rcases fin3_or w with rfl | rfl | rfl
      · rw [D.edgeLabel_symm]; exact h02
      · rw [D.edgeLabel_symm]; exact h12
      · exact D.edgeLabel_self 2
    · left
      have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      refine ⟨D.vertexLabel 1, D.edgeLabel 0 1, D.vertexLabel 0, D.edgeLabel 0 2, D.vertexLabel 2,
        h01, h02, isIso_iff.mpr ⟨Iso.mk (Equiv.swap 0 1) ?_ ?_⟩⟩
      · intro i; rcases fin3_or i with rfl | rfl | rfl <;> simp [hs2]
      · intro i j
        rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
          simp [hs2, h12, D.edgeLabel_symm 1 0, D.edgeLabel_symm 2 0, D.edgeLabel_symm 2 1]
    · left
      refine ⟨D.vertexLabel 0, D.edgeLabel 0 1, D.vertexLabel 1, D.edgeLabel 1 2, D.vertexLabel 2,
        h01, h12, ?_⟩
      have heq : D = mkChain3 (D.vertexLabel 0) (D.edgeLabel 0 1) (D.vertexLabel 1)
          (D.edgeLabel 1 2) (D.vertexLabel 2) := by
        ext i j
        · rcases fin3_or i with rfl | rfl | rfl <;> simp
        · rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
            simp [h02, D.edgeLabel_symm 1 0, D.edgeLabel_symm 2 0, D.edgeLabel_symm 2 1]
      exact heq ▸ IsIso.refl D
    · right
      refine ⟨D.vertexLabel 0, D.vertexLabel 1, D.vertexLabel 2, D.edgeLabel 0 1, D.edgeLabel 1 2,
        D.edgeLabel 0 2, h01, h12, h02, ?_⟩
      have heq : D = mkCycle3 (D.vertexLabel 0) (D.vertexLabel 1) (D.vertexLabel 2)
          (D.edgeLabel 0 1) (D.edgeLabel 1 2) (D.edgeLabel 0 2) := by
        ext i j
        · rcases fin3_or i with rfl | rfl | rfl <;> simp
        · rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
            simp [D.edgeLabel_symm 1 0, D.edgeLabel_symm 2 0, D.edgeLabel_symm 2 1]
      exact heq ▸ IsIso.refl D
  · rintro (⟨d₀, e₀₁, d₁, e₁₂, d₂, h01, h12, hiso⟩ |
      ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, h01, h12, _, hiso⟩)
    · exact hiso.isConnected_iff.mpr ((isConnected_mkChain3_iff _ _ _ _ _).mpr ⟨h01, h12⟩)
    · exact hiso.isConnected_iff.mpr (isConnected_mkCycle3_of_ne_one h01 h12)

end GraphTopology

/-! ### 2. Diagram reflection formulas and unconditional $A_1 \times A_1$ / $A_3$ arithmeticity -/

section UnconditionalA3AndDisconnected

private lemma qInt_two_eq {R : Type*} [Ring R] (u : R) :
    QAnalogue.qInt u 2 = 1 + u := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one]

private lemma ofBraiding_reflectBraiding_vertexLabel {I G : Type*} [DecidableEq I] [CommGroup G]
    (q : Matrix I I G) {i : I} {c : I → ℤ} (hci : c i = 2) (j : I) :
    (ofBraiding (reflectBraiding i c q)).vertexLabel j =
      if j = i then (ofBraiding q).vertexLabel i
      else (ofBraiding q).vertexLabel j * (ofBraiding q).vertexLabel i ^ (c j ^ 2) *
        ((ofBraiding q).edgeLabel i j) ^ (-c j) := by
  rw [ofBraiding_vertexLabel]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, ofBraiding_vertexLabel, reflectBraiding_self_self hci]
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, ↓reduceIte, ofBraiding_vertexLabel, ofBraiding_edgeLabel_of_ne q hij,
      reflectBraiding_diag]

private lemma ofBraiding_reflectBraiding_edgeLabel_of_ne {I G : Type*} [DecidableEq I]
    [CommGroup G] (q : Matrix I I G) {i : I} {c : I → ℤ} (hci : c i = 2) {j k : I} (hjk : j ≠ k) :
    (ofBraiding (reflectBraiding i c q)).edgeLabel j k =
      if j = i then (ofBraiding q).vertexLabel i ^ (2 * c k) * ((ofBraiding q).edgeLabel i k)⁻¹
      else if k = i then
        (ofBraiding q).vertexLabel i ^ (2 * c j) * ((ofBraiding q).edgeLabel j i)⁻¹
      else (ofBraiding q).edgeLabel j k * (ofBraiding q).vertexLabel i ^ (2 * c j * c k) *
        ((ofBraiding q).edgeLabel i k) ^ (-c j) * ((ofBraiding q).edgeLabel i j) ^ (-c k) := by
  rw [ofBraiding_edgeLabel_of_ne _ hjk]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, ofBraiding_vertexLabel, ofBraiding_edgeLabel_of_ne q hjk,
      mutualBraiding_reflectBraiding_self_left hci]
  · simp only [hji, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, ofBraiding_vertexLabel, ofBraiding_edgeLabel_of_ne q hjk,
        mutualBraiding_reflectBraiding_self_right hci]
    · have hij : i ≠ j := Ne.symm hji
      have hik : i ≠ k := Ne.symm hki
      simp only [hki, ↓reduceIte, ofBraiding_edgeLabel_of_ne q hjk, ofBraiding_vertexLabel,
        ofBraiding_edgeLabel_of_ne q hik, ofBraiding_edgeLabel_of_ne q hij,
        mutualBraiding_reflectBraiding]

private lemma cartan_neg_one_of_adj {I K : Type*} [Field K] (q : Matrix I I Kˣ) {i j : I}
    (hij : i ≠ j) (hmut : mutualBraiding q i j ≠ 1)
    (hcond : q i i * mutualBraiding q i j = 1 ∨ q i i = -1) :
    IsAdmissibleAt (valMatrix q) i j ∧ braidedCartanInt (valMatrix q) i j = -1 := by
  have hz0 : serreFactor (valMatrix q) i j 0 ≠ 0 := by
    rw [serreFactor_zero, mutualBraiding_valMatrix, sub_ne_zero]
    intro h1; exact hmut (Units.ext h1.symm)
  have hz1 : serreFactor (valMatrix q) i j 1 = 0 := by
    rw [serreFactor_def, mutualBraiding_valMatrix, valMatrix_apply, pow_one]
    rcases hcond with hmul | hneg
    · have hmK : Units.val (q i i) * Units.val (mutualBraiding q i j) = 1 :=
        by simpa using congrArg Units.val hmul
      rw [hmK, sub_self, mul_zero]
    · rw [hneg, Units.val_neg, Units.val_one, qInt_two_eq]
      ring
  have hadm := rootStringLen_eq_of_serreFactor_eq_zero hij hz1
    (fun s hs ↦ by
      have hs0 : s = 0 := by omega
      subst hs0
      exact hz0)
  exact ⟨hadm.1, by rw [braidedCartanInt_of_ne _ hij, hadm.2]; rfl⟩

private lemma cartan_zero_of_comm {I K : Type*} [Field K] (q : Matrix I I Kˣ) {i j : I}
    (hij : i ≠ j) (hmut : mutualBraiding q i j = 1) :
    IsAdmissibleAt (valMatrix q) i j ∧ braidedCartanInt (valMatrix q) i j = 0 := by
  have hz0 : serreFactor (valMatrix q) i j 0 = 0 := by
    rw [serreFactor_zero, mutualBraiding_valMatrix, hmut, Units.val_one, sub_self]
  have hadm := rootStringLen_eq_of_serreFactor_eq_zero hij hz0 (fun s hs ↦ by omega)
  exact ⟨hadm.1, by rw [braidedCartanInt_of_ne _ hij, hadm.2]; rfl⟩

/-- Over any field `K`, the disconnected rank-two diagram `mkFin2 d₀ 1 d₁` is arithmetic if and
only if `d₀ ≠ 1` and `d₁ ≠ 1` ($A_1 \times A_1$ root system with four real roots). -/
theorem isArithmetic_mkFin2_one_iff {K : Type*} [Field K] (d₀ d₁ : Kˣ) :
    (mkFin2 d₀ 1 d₁).IsArithmetic ↔ d₀ ≠ 1 ∧ d₁ ≠ 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h.vertexLabel_ne_one 0, by simpa using h.vertexLabel_ne_one 1⟩
  · rintro ⟨hd0, hd1⟩
    let Q0 : Matrix (Fin 2) (Fin 2) Kˣ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then d₀ else d₁) else 1
    have hof : ofBraiding Q0 = mkFin2 d₀ 1 d₁ := by
      ext i j
      · rcases fin2_or i with rfl | rfl <;> simp [Q0]
      · rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
          simp [Q0, mutualBraiding_def]
    have hmut01 : ∀ {i j : Fin 2}, i ≠ j → mutualBraiding Q0 i j = 1 := by
      intro i j hij
      rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        first | exact absurd rfl hij | simp [Q0, mutualBraiding_def]
    have hcartan : ∀ k a : Fin 2,
        braidedCartanInt (valMatrix Q0) k a = if a = k then 2 else 0 := by
      intro k a
      by_cases hak : a = k
      · subst hak; simp [braidedCartanInt_self]
      · rw [(cartan_zero_of_comm Q0 (Ne.symm hak) (hmut01 (Ne.symm hak))).2]
        simp [hak]
    have hstep_all : ∀ k : Fin 2, reflMatrix Q0 k = Q0 := by
      have cancel4 : ∀ u : Kˣ, u * u ^ 4 * (u ^ 2)⁻¹ * (u ^ 2)⁻¹ = u := by
        intro u
        have h4 : u ^ 4 = u ^ 2 * u ^ 2 := by rw [← pow_add]
        rw [h4, mul_assoc u, mul_assoc (u ^ 2), mul_inv_cancel, mul_one, mul_assoc,
          mul_inv_cancel, mul_one]
      intro k; ext a b
      rw [reflMatrix, reflectBraiding_apply, hcartan k a, hcartan k b]
      rcases fin2_or k with rfl | rfl <;>
        rcases fin2_or a with rfl | rfl <;>
        rcases fin2_or b with rfl | rfl <;>
        simp [Q0, cancel4]
    have hdiag_word : ∀ w : List (Fin 2), reflMatrixWord Q0 w = Q0 := by
      intro w
      induction w with
      | nil => rfl
      | cons k w ih => rw [reflMatrixWord_cons, hstep_all k, ih]
    rw [← hof, isArithmetic_ofBraiding_iff, isArithmeticBraiding_iff]
    refine ⟨fun w i j ↦ ?_, fun w i ↦ ?_, ?_⟩
    · rw [hdiag_word w]
      by_cases hij : i = j
      · subst hij; exact isAdmissibleAt_self _ i
      · exact (cartan_zero_of_comm Q0 hij (hmut01 hij)).1
    · rw [hdiag_word w]
      rcases fin2_or i with rfl | rfl
      · simpa [Q0] using hd0
      · simpa [Q0] using hd1
    · refine Set.Finite.subset
        (s := {Finsupp.single 0 1, -Finsupp.single 0 1, Finsupp.single 1 1, -Finsupp.single 1 1})
        (by simp) ?_
      intro v hv
      rcases mem_weylRealRoots_iff.mp hv with ⟨w, j, rfl⟩
      have hmem : ∀ w' : List (Fin 2), ∀ u : Fin 2 →₀ ℤ,
          u ∈ ({Finsupp.single 0 1, -Finsupp.single 0 1,
            Finsupp.single 1 1, -Finsupp.single 1 1} : Set (Fin 2 →₀ ℤ)) →
          reflectVecWord Q0 w' u ∈
            ({Finsupp.single 0 1, -Finsupp.single 0 1,
              Finsupp.single 1 1, -Finsupp.single 1 1} : Set (Fin 2 →₀ ℤ)) := by
        intro w'
        induction w' with
        | nil => intro u hu; exact hu
        | cons k w' ih =>
          intro u hu
          rw [reflectVecWord_cons, hstep_all k]
          have hw' := ih u hu
          have hc_fn : braidedCartanMatrix (valMatrix Q0) k = fun a : Fin 2 ↦
              if a = k then (2 : ℤ) else 0 := funext (hcartan k)
          rw [hc_fn]
          rcases hw' with hw' | hw' | hw' | hw' <;> rw [hw'] <;>
            rcases fin2_or k with rfl | rfl
          · right; left; ext a; fin_cases a <;> simp [reflectVec_apply]
          · left; ext a; fin_cases a <;> simp [reflectVec_apply]
          · left; ext a; fin_cases a <;> simp [reflectVec_apply]
          · right; left; ext a; fin_cases a <;> simp [reflectVec_apply]
          · right; right; left; ext a; fin_cases a <;> simp [reflectVec_apply]
          · right; right; right; ext a; fin_cases a <;> simp [reflectVec_apply]
          · right; right; right; ext a; fin_cases a <;> simp [reflectVec_apply]
          · right; right; left; ext a; fin_cases a <;> simp [reflectVec_apply]
      apply hmem w (Finsupp.single j 1)
      rcases fin2_or j with rfl | rfl <;> simp

private def a3Cartan : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 2  | 0, 1 => -1 | 0, 2 => 0
  | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => -1
  | 2, 0 => 0  | 2, 1 => -1 | 2, 2 => 2

private def a3ReflVec (i : Fin 3) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  let dot := v 0 * a3Cartan i 0 + v 1 * a3Cartan i 1 + v 2 * a3Cartan i 2
  fun k ↦ v k - if k = i then dot else 0

private def a3RootFinset : Finset (Fin 3 → ℤ) :=
  {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
   ![1, 1, 0], ![-1, -1, 0], ![0, 1, 1], ![0, -1, -1], ![1, 1, 1], ![-1, -1, -1]}

private lemma a3ReflVec_mem (i : Fin 3) (v : Fin 3 → ℤ) (hv : v ∈ a3RootFinset) :
    a3ReflVec i v ∈ a3RootFinset := by
  revert v hv; revert i; decide

private lemma a3Single_mem (j : Fin 3) :
    ![if (0 : Fin 3) = j then (1 : ℤ) else 0,
      if (1 : Fin 3) = j then (1 : ℤ) else 0,
      if (2 : Fin 3) = j then (1 : ℤ) else 0] ∈ a3RootFinset := by
  revert j; decide

private lemma coe_reflectVec_eq_a3ReflVec (i : Fin 3) (v : Fin 3 →₀ ℤ) (k : Fin 3) :
    reflectVec i (a3Cartan i) v k = a3ReflVec i (fun a ↦ v a) k := by
  rw [reflectVec_apply]
  have hsum : v.sum (fun a t ↦ t * a3Cartan i a) =
      v 0 * a3Cartan i 0 + v 1 * a3Cartan i 1 + v 2 * a3Cartan i 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  rw [hsum]
  dsimp [a3ReflVec]
  by_cases hki : k = i
  · subst hki; simp
  · have hik : i ≠ k := Ne.symm hki
    simp [hki, hik]

private lemma isSimpleChain_three_iff_explicit {K : Type*} [Field K]
    (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    (IsSimpleChain (by decide : 2 ≤ 3) D ∧ ∀ k : Fin 3, D.vertexLabel k ≠ 1) ↔
      ∃ d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ,
        D = mkChain3 d₀ e₀₁ d₁ e₁₂ d₂ ∧
        d₀ ≠ 1 ∧ d₁ ≠ 1 ∧ d₂ ≠ 1 ∧ e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧
        (d₀ * e₀₁ = 1 ∨ d₀ = -1) ∧
        ((d₁ = -1 ∧ e₀₁ * e₁₂ = 1) ∨ (d₁ * e₀₁ = 1 ∧ d₁ * e₁₂ = 1)) ∧
        (d₂ * e₁₂ = 1 ∨ d₂ = -1) := by
  have hf1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have hf32 : (⟨3 - 2, by omega⟩ : Fin 3) = 1 := rfl
  have hf1m : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
  have hf1p : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 3) = 2 := rfl
  constructor
  · rintro ⟨hsc, hdiag⟩
    rw [isSimpleChain_iff, isLabelledChain_def] at hsc
    rcases hsc with ⟨hchain, hvcond⟩
    have h01 : D.edgeLabel 0 1 ≠ 1 := (hchain 0 1 (by decide)).mpr (by decide)
    have h12 : D.edgeLabel 1 2 ≠ 1 := (hchain 1 2 (by decide)).mpr (by decide)
    have h02 : D.edgeLabel 0 2 = 1 := by
      by_contra hne
      have habs := (hchain 0 2 (by decide)).mp hne
      norm_num at habs
    have heq : D = mkChain3 (D.vertexLabel 0) (D.edgeLabel 0 1) (D.vertexLabel 1)
        (D.edgeLabel 1 2) (D.vertexLabel 2) := by
      ext i j
      · rcases fin3_or i with rfl | rfl | rfl <;> simp
      · rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
          simp [h02, D.edgeLabel_symm 1 0, D.edgeLabel_symm 2 0, D.edgeLabel_symm 2 1]
    have hv0 := (simpleChainVertexCond_of_zero (by decide) D (k := 0) rfl).mp (hvcond 0)
    rw [hf1] at hv0
    have hv2 := (simpleChainVertexCond_of_last (by decide) D (k := 2) rfl).mp (hvcond 2)
    rw [hf32, D.edgeLabel_symm 2 1] at hv2
    have hv1 := (simpleChainVertexCond_of_interior (by decide) D (k := 1)
      (by decide) (by decide)).mp (hvcond 1)
    rw [hf1m, hf1p, D.edgeLabel_symm 1 0] at hv1
    refine ⟨D.vertexLabel 0, D.edgeLabel 0 1, D.vertexLabel 1, D.edgeLabel 1 2, D.vertexLabel 2,
      heq, hdiag 0, hdiag 1, hdiag 2, h01, h12, ?_, ?_, ?_⟩
    · rcases mul_eq_zero.mp hv0 with h1 | h2
      · exact Or.inl (Units.ext (by simpa using sub_eq_zero.mp h1))
      · exact Or.inr (Units.ext (by simpa using eq_neg_of_add_eq_zero_left h2))
    · rcases hv1 with ⟨hd, he⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Units.ext (by simpa using eq_neg_of_add_eq_zero_left hd),
          Units.ext (by simpa using sub_eq_zero.mp he)⟩
      · exact Or.inr ⟨Units.ext (by simpa using h1), Units.ext (by simpa using h2)⟩
    · rcases mul_eq_zero.mp hv2 with h1 | h2
      · exact Or.inl (Units.ext (by simpa using sub_eq_zero.mp h1))
      · exact Or.inr (Units.ext (by simpa using eq_neg_of_add_eq_zero_left h2))
  · rintro ⟨d₀, e₀₁, d₁, e₁₂, d₂, rfl, hd0, hd1, hd2, h01, h12, hc0, hc1, hc2⟩
    refine ⟨isSimpleChain_iff.mpr ⟨?_, fun k ↦ ?_⟩, fun k ↦ ?_⟩
    · rw [isLabelledChain_def]
      intro a b hab
      rcases fin3_or a with rfl | rfl | rfl <;> rcases fin3_or b with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | simp [h01, h12]
    · rcases fin3_or k with rfl | rfl | rfl
      · rw [simpleChainVertexCond_of_zero (by decide) _ rfl, hf1]
        simp only [mkChain3_vertexLabel_zero, mkChain3_edgeLabel_zero_one]
        rcases hc0 with hm | rfl
        · have hmK : (d₀ : K) * (e₀₁ : K) = 1 := by simpa using congrArg Units.val hm
          rw [hmK, sub_self, zero_mul]
        · simp
      · rw [simpleChainVertexCond_of_interior (by decide) _ (by decide) (by decide), hf1m, hf1p]
        simp only [mkChain3_vertexLabel_one, mkChain3_edgeLabel_one_zero,
          mkChain3_edgeLabel_one_two]
        rcases hc1 with ⟨rfl, hprod⟩ | ⟨hm1, hm2⟩
        · exact Or.inl ⟨by simp, sub_eq_zero.mpr (by simpa using congrArg Units.val hprod)⟩
        · exact Or.inr ⟨by simpa using congrArg Units.val hm1,
            by simpa using congrArg Units.val hm2⟩
      · rw [simpleChainVertexCond_of_last (by decide) _ rfl, hf32]
        simp only [mkChain3_vertexLabel_two, mkChain3_edgeLabel_two_one]
        rcases hc2 with hm | rfl
        · have hmK : (d₂ : K) * (e₁₂ : K) = 1 := by simpa using congrArg Units.val hm
          rw [hmK, sub_self, zero_mul]
        · simp
    · rcases fin3_or k with rfl | rfl | rfl <;> simp [hd0, hd1, hd2]

private lemma a3_cartan_of_simpleChain {K : Type*} [Field K] {q : Matrix (Fin 3) (Fin 3) Kˣ}
    (hsc : IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding q))
    (hdiag : ∀ k : Fin 3, (ofBraiding q).vertexLabel k ≠ 1) :
    ∀ i j : Fin 3,
      IsAdmissibleAt (valMatrix q) i j ∧
        braidedCartanInt (valMatrix q) i j = a3Cartan i j := by
  obtain ⟨d₀, e₀₁, d₁, e₁₂, d₂, heq, _, _, _, h01, h12, hc0, hc1, hc2⟩ :=
    (isSimpleChain_three_iff_explicit (ofBraiding q)).mp ⟨hsc, hdiag⟩
  have hq0 : q 0 0 = d₀ := by simpa using congrArg (fun D ↦ D.vertexLabel 0) heq
  have hq1 : q 1 1 = d₁ := by simpa using congrArg (fun D ↦ D.vertexLabel 1) heq
  have hq2 : q 2 2 = d₂ := by simpa using congrArg (fun D ↦ D.vertexLabel 2) heq
  have hm01 : mutualBraiding q 0 1 = e₀₁ := by
    have h := congrArg (fun D ↦ D.edgeLabel 0 1) heq
    rwa [ofBraiding_edgeLabel_of_ne q (i := 0) (j := 1) (by decide),
      mkChain3_edgeLabel_zero_one] at h
  have hm12 : mutualBraiding q 1 2 = e₁₂ := by
    have h := congrArg (fun D ↦ D.edgeLabel 1 2) heq
    rwa [ofBraiding_edgeLabel_of_ne q (i := 1) (j := 2) (by decide),
      mkChain3_edgeLabel_one_two] at h
  have hm02 : mutualBraiding q 0 2 = 1 := by
    have h := congrArg (fun D ↦ D.edgeLabel 0 2) heq
    rwa [ofBraiding_edgeLabel_of_ne q (i := 0) (j := 2) (by decide),
      mkChain3_edgeLabel_zero_two] at h
  intro i j
  rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl
  · exact ⟨isAdmissibleAt_self _ 0, braidedCartanInt_self _ 0⟩
  · exact cartan_neg_one_of_adj q (by decide) (hm01 ▸ h01) (hq0 ▸ hm01 ▸ hc0)
  · exact cartan_zero_of_comm q (by decide) hm02
  · refine cartan_neg_one_of_adj q (by decide) (by rw [mutualBraiding_symm, hm01]; exact h01) ?_
    rw [hq1, mutualBraiding_symm, hm01]
    exact hc1.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1)
  · exact ⟨isAdmissibleAt_self _ 1, braidedCartanInt_self _ 1⟩
  · refine cartan_neg_one_of_adj q (by decide) (hm12 ▸ h12) ?_
    rw [hq1, hm12]
    exact hc1.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.2)
  · exact cartan_zero_of_comm q (by decide) (by rw [mutualBraiding_symm, hm02])
  · exact cartan_neg_one_of_adj q (by decide) (by rw [mutualBraiding_symm, hm12]; exact h12)
      (by rw [hq2, mutualBraiding_symm, hm12]; exact hc2)
  · exact ⟨isAdmissibleAt_self _ 2, braidedCartanInt_self _ 2⟩

private lemma ofBraiding_reflectBraiding_mkChain3 {K : Type*} [Field K]
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ}
    (heq : ofBraiding q = mkChain3 d₀ e₀₁ d₁ e₁₂ d₂) (i : Fin 3) :
    ofBraiding (reflectBraiding i (a3Cartan i) q) =
      match i with
      | 0 => mkChain3 d₀ (d₀ ^ (-2 : ℤ) * e₀₁⁻¹) (d₁ * d₀ * e₀₁) e₁₂ d₂
      | 1 => mkCycle3 (d₀ * d₁ * e₀₁) d₁ (d₂ * d₁ * e₁₂)
               (d₁ ^ (-2 : ℤ) * e₀₁⁻¹) (d₁ ^ (-2 : ℤ) * e₁₂⁻¹) (d₁ ^ (2 : ℤ) * e₁₂ * e₀₁)
      | 2 => mkChain3 d₀ e₀₁ (d₁ * d₂ * e₁₂) (d₂ ^ (-2 : ℤ) * e₁₂⁻¹) d₂ := by
  have hci : a3Cartan i i = 2 := by rcases fin3_or i with rfl | rfl | rfl <;> rfl
  ext u v
  · rw [ofBraiding_reflectBraiding_vertexLabel q hci u, heq]
    rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or u with rfl | rfl | rfl <;>
      simp [a3Cartan, mul_assoc]
  · by_cases huv : u = v
    · subst huv
      rcases fin3_or i with rfl | rfl | rfl <;> simp
    · rw [ofBraiding_reflectBraiding_edgeLabel_of_ne q hci huv, heq]
      rcases fin3_or i with rfl | rfl | rfl <;>
        rcases fin3_or u with rfl | rfl | rfl <;>
        rcases fin3_or v with rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | simp [a3Cartan, mul_assoc, mul_comm e₀₁ e₁₂]

private lemma simpleChain_preserved_reflMatrix {K : Type*} [Field K] [CharZero K]
    {q : Matrix (Fin 3) (Fin 3) Kˣ}
    (hsc : IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding q))
    (hdiag : ∀ k : Fin 3, (ofBraiding q).vertexLabel k ≠ 1) (i : Fin 3) :
    IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding (reflMatrix q i)) ∧
      ∀ k : Fin 3, (ofBraiding (reflMatrix q i)).vertexLabel k ≠ 1 := by
  have hneg1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  have hc_row : braidedCartanInt (valMatrix q) i = a3Cartan i :=
    funext fun j ↦ (a3_cartan_of_simpleChain hsc hdiag i j).2
  change IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding (reflectBraiding i _ q)) ∧
    ∀ k : Fin 3, (ofBraiding (reflectBraiding i _ q)).vertexLabel k ≠ 1
  rw [hc_row, isSimpleChain_three_iff_explicit]
  obtain ⟨d₀, e₀₁, d₁, e₁₂, d₂, heq, hd0, hd1, hd2, h01, h12, hc0, hc1, hc2⟩ :=
    (isSimpleChain_three_iff_explicit (ofBraiding q)).mp ⟨hsc, hdiag⟩
  rw [ofBraiding_reflectBraiding_mkChain3 heq i]
  have zpow_inv_sq : ∀ {x y : Kˣ}, x * y = 1 → x ^ (-2 : ℤ) * y⁻¹ = y := by
    intro x y hxy
    have hx : x = y⁻¹ := eq_inv_of_mul_eq_one_left hxy
    rw [hx, show (-2 : ℤ) = -1 + -1 by ring, zpow_add, zpow_neg_one, inv_inv, mul_assoc,
      mul_inv_cancel, mul_one]
  rcases fin3_or i with rfl | rfl | rfl
  · rcases hc0 with hm0 | rfl
    · refine ⟨d₀, e₀₁, d₁, e₁₂, d₂, ?_, hd0, hd1, hd2, h01, h12, Or.inl hm0, hc1, hc2⟩
      rw [zpow_inv_sq hm0, mul_assoc, hm0, mul_one]
    · refine ⟨-1, e₀₁⁻¹, -(d₁ * e₀₁), e₁₂, d₂, ?_, hneg1, ?_, hd2, inv_ne_one.mpr h01, h12,
        Or.inr rfl, ?_, hc2⟩
      · simp
      · rcases hc1 with ⟨rfl, _⟩ | ⟨hm1, _⟩
        · simpa using h01
        · rw [hm1]; exact hneg1
      · rcases hc1 with ⟨rfl, hprod⟩ | ⟨hm1, hm2⟩
        · exact Or.inr ⟨by simp, by simpa using hprod⟩
        · exact Or.inl ⟨by simp [hm1], by
            have he : e₀₁⁻¹ = d₁ := inv_eq_of_mul_eq_one_left hm1
            rwa [he]⟩
  · rcases hc1 with ⟨rfl, hprod⟩ | ⟨hm10, hm12_eq⟩
    · have he02 : (-1 : Kˣ) ^ (2 : ℤ) * e₁₂ * e₀₁ = 1 := by simp [mul_comm e₁₂, hprod]
      refine ⟨-(d₀ * e₀₁), e₀₁⁻¹, -1, e₁₂⁻¹, -(d₂ * e₁₂), ?_, ?_, hneg1, ?_,
        inv_ne_one.mpr h01, inv_ne_one.mpr h12, ?_,
        Or.inl ⟨rfl, by rw [← mul_inv, hprod, inv_one]⟩, ?_⟩
      · rw [he02, mkCycle3_one_eq_mkChain3]; simp
      · rcases hc0 with hm0 | rfl
        · rw [hm0]; exact hneg1
        · simpa using h01
      · rcases hc2 with hm2 | rfl
        · rw [hm2]; exact hneg1
        · simpa using h12
      · rcases hc0 with hm0 | rfl
        · exact Or.inr (by simp [hm0])
        · exact Or.inl (by simp)
      · rcases hc2 with hm2 | rfl
        · exact Or.inr (by simp [hm2])
        · exact Or.inl (by simp)
    · have he02 : d₁ ^ (2 : ℤ) * e₁₂ * e₀₁ = 1 := by
        calc d₁ ^ (2 : ℤ) * e₁₂ * e₀₁
            = (d₁ * e₁₂) * (d₁ * e₀₁) := by
                rw [show (2 : ℤ) = 1 + 1 by ring, zpow_add, zpow_one]
                ac_rfl
          _ = 1 := by rw [hm12_eq, hm10, one_mul]
      refine ⟨d₀, e₀₁, d₁, e₁₂, d₂, ?_, hd0, hd1, hd2, h01, h12, hc0, Or.inr ⟨hm10, hm12_eq⟩,
        hc2⟩
      rw [he02, mkCycle3_one_eq_mkChain3, zpow_inv_sq hm10, zpow_inv_sq hm12_eq,
        mul_assoc d₀, hm10, mul_one, mul_assoc d₂, hm12_eq, mul_one]
  · rcases hc2 with hm2 | rfl
    · refine ⟨d₀, e₀₁, d₁, e₁₂, d₂, ?_, hd0, hd1, hd2, h01, h12, hc0, hc1, Or.inl hm2⟩
      change mkChain3 d₀ e₀₁ (d₁ * d₂ * e₁₂) (d₂ ^ (-2 : ℤ) * e₁₂⁻¹) d₂ =
        mkChain3 d₀ e₀₁ d₁ e₁₂ d₂
      rw [zpow_inv_sq hm2, mul_assoc, hm2, mul_one]
    · refine ⟨d₀, e₀₁, -(d₁ * e₁₂), e₁₂⁻¹, -1, ?_, hd0, ?_, hneg1, h01, inv_ne_one.mpr h12,
        hc0, ?_, Or.inr rfl⟩
      · change mkChain3 d₀ e₀₁ (d₁ * -1 * e₁₂) ((-1 : Kˣ) ^ (-2 : ℤ) * e₁₂⁻¹) (-1) =
          mkChain3 d₀ e₀₁ (-(d₁ * e₁₂)) e₁₂⁻¹ (-1)
        simp
      · rcases hc1 with ⟨rfl, _⟩ | ⟨_, hm2⟩
        · simpa using h12
        · rw [hm2]; exact hneg1
      · rcases hc1 with ⟨rfl, hprod⟩ | ⟨hm1, hm2⟩
        · exact Or.inr ⟨by simpa [mul_comm] using hprod, by simp⟩
        · exact Or.inl ⟨by simp [hm2], by
            have he : e₁₂⁻¹ = d₁ := inv_eq_of_mul_eq_one_left hm2
            rw [he, mul_comm]; exact hm1⟩

/-- Over any field `K` of characteristic zero, every rank-three generalized Dynkin diagram `D`
satisfying `IsSimpleChain` with `D.vertexLabel k ≠ 1` for all `k : Fin 3` is unconditionally
arithmetic (standard Lean axioms alone, $A_3$ root system of size $12$). -/
theorem isArithmetic_of_isSimpleChain_three {K : Type*} [Field K] [CharZero K]
    {D : GeneralizedDynkinDiagram (Fin 3) Kˣ}
    (hsc : IsSimpleChain (by decide : 2 ≤ 3) D)
    (hdiag : ∀ k : Fin 3, D.vertexLabel k ≠ 1) :
    D.IsArithmetic := by
  let Q0 := D.toUpperBraiding
  have hword_inv : ∀ (w : List (Fin 3)) (q : Matrix (Fin 3) (Fin 3) Kˣ),
      IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding q) →
      (∀ k : Fin 3, (ofBraiding q).vertexLabel k ≠ 1) →
      IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding (reflMatrixWord q w)) ∧
        ∀ k : Fin 3, (ofBraiding (reflMatrixWord q w)).vertexLabel k ≠ 1 := by
    intro w
    induction w with
    | nil => intro q h1 h2; exact ⟨h1, h2⟩
    | cons i _ ih =>
      intro q h1 h2
      have hstep := simpleChain_preserved_reflMatrix h1 h2 i
      exact ih (reflMatrix q i) hstep.1 hstep.2
  have hQ0_sc : IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding Q0) := by
    rwa [ofBraiding_toUpperBraiding]
  have hQ0_d : ∀ k : Fin 3, (ofBraiding Q0).vertexLabel k ≠ 1 := by
    rwa [ofBraiding_toUpperBraiding]
  rw [isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff]
  refine ⟨fun w i j ↦ (a3_cartan_of_simpleChain (hword_inv w Q0 hQ0_sc hQ0_d).1
      (hword_inv w Q0 hQ0_sc hQ0_d).2 i j).1,
    fun w i ↦ by simpa using (hword_inv w Q0 hQ0_sc hQ0_d).2 i, ?_⟩
  let rootSetFinsupp : Finset (Fin 3 →₀ ℤ) :=
    a3RootFinset.image Finsupp.equivFunOnFinite.symm
  refine rootSetFinsupp.finite_toSet.subset ?_
  intro v hv
  rcases mem_weylRealRoots_iff.mp hv with ⟨w, j, rfl⟩
  have hmem_word : ∀ (l : List (Fin 3)) (q : Matrix (Fin 3) (Fin 3) Kˣ),
      IsSimpleChain (by decide : 2 ≤ 3) (ofBraiding q) →
      (∀ k : Fin 3, (ofBraiding q).vertexLabel k ≠ 1) →
      ∀ u : Fin 3 →₀ ℤ, (fun a ↦ u a) ∈ a3RootFinset →
      (fun a ↦ reflectVecWord q l u a) ∈ a3RootFinset := by
    intro l
    induction l with
    | nil => intro _ _ _ u hu; exact hu
    | cons i l ih =>
      intro q hsc_q hd_q u hu
      have hstep := simpleChain_preserved_reflMatrix hsc_q hd_q i
      have hu' := ih (reflMatrix q i) hstep.1 hstep.2 u hu
      have hc_eq : braidedCartanMatrix (valMatrix q) i = a3Cartan i :=
        funext fun b ↦ (a3_cartan_of_simpleChain hsc_q hd_q i b).2
      rw [reflectVecWord_cons, hc_eq]
      have hfn : (fun a ↦ reflectVec i (a3Cartan i) (reflectVecWord (reflMatrix q i) l u) a) =
          a3ReflVec i (fun a ↦ reflectVecWord (reflMatrix q i) l u a) :=
        funext (coe_reflectVec_eq_a3ReflVec i _)
      rw [hfn]
      exact a3ReflVec_mem i _ hu'
  have hin : (fun a ↦ reflectVecWord Q0 w (Finsupp.single j 1) a) ∈ a3RootFinset := by
    refine hmem_word w Q0 hQ0_sc hQ0_d (Finsupp.single j 1) ?_
    have hsingle : (fun a : Fin 3 ↦ Finsupp.single j (1 : ℤ) a) =
        ![if (0 : Fin 3) = j then (1 : ℤ) else 0,
          if (1 : Fin 3) = j then (1 : ℤ) else 0,
          if (2 : Fin 3) = j then (1 : ℤ) else 0] := by
      ext a; rcases fin3_or a with rfl | rfl | rfl <;> simp [Finsupp.single_apply, eq_comm]
    rw [hsingle]
    exact a3Single_mem j
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨fun a ↦ reflectVecWord Q0 w (Finsupp.single j 1) a, hin,
    Finsupp.equivFunOnFinite.symm_apply_apply _⟩

/-- Every rank-three Heckenberger simple chain `simpleChainGDD 3 q S` (`q ≠ 1`) over a field of
characteristic zero is unconditionally arithmetic. -/
theorem isArithmetic_simpleChainGDD_three {K : Type*} [Field K] [CharZero K]
    {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin 3)) :
    (simpleChainGDD 3 q S).IsArithmetic := by
  have hneg1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  have hqinv : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  refine isArithmetic_of_isSimpleChain_three (isSimpleChain_simpleChainGDD (by decide) hq S) ?_
  intro k
  by_cases hk : k.1 + 1 < 3
  · rw [simpleChainGDD_vertexLabel_of_lt q S hk]
    classical
    have hne : ∀ u v : Kˣ, u ≠ 1 → (if u = v then v⁻¹ else -1) ≠ 1 := by
      intro u v hu
      by_cases huv : u = v
      · subst huv; simp [hu]
      · simp [huv, hneg1]
    refine hne _ _ ?_
    by_cases hkS : k ∈ S <;> simp [hkS, hq, hqinv]
  · rw [simpleChainGDD_vertexLabel_of_not_lt q S hk]
    split_ifs <;> assumption

end UnconditionalA3AndDisconnected

/-! ### 3. Unconditional arithmeticity of $D(2, 1; \alpha)$ cycles and chains (14 real roots) -/

section UnconditionalD21Alpha

private def d21Cartan : Fin 4 → Fin 3 → Fin 3 → ℤ
  | 0, 0, 0 => 2  | 0, 0, 1 => -1 | 0, 0, 2 => -1
  | 0, 1, 0 => -1 | 0, 1, 1 => 2  | 0, 1, 2 => -1
  | 0, 2, 0 => -1 | 0, 2, 1 => -1 | 0, 2, 2 => 2
  | 1, 0, 0 => 2  | 1, 0, 1 => -1 | 1, 0, 2 => -1
  | 1, 1, 0 => -1 | 1, 1, 1 => 2  | 1, 1, 2 => 0
  | 1, 2, 0 => -1 | 1, 2, 1 => 0  | 1, 2, 2 => 2
  | 2, 0, 0 => 2  | 2, 0, 1 => -1 | 2, 0, 2 => 0
  | 2, 1, 0 => -1 | 2, 1, 1 => 2  | 2, 1, 2 => -1
  | 2, 2, 0 => 0  | 2, 2, 1 => -1 | 2, 2, 2 => 2
  | 3, 0, 0 => 2  | 3, 0, 1 => 0  | 3, 0, 2 => -1
  | 3, 1, 0 => 0  | 3, 1, 1 => 2  | 3, 1, 2 => -1
  | 3, 2, 0 => -1 | 3, 2, 1 => -1 | 3, 2, 2 => 2

private def d21Trans : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 2
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 0

private def d21ReflVec (t : Fin 4) (i : Fin 3) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  let dot := v 0 * d21Cartan t i 0 + v 1 * d21Cartan t i 1 + v 2 * d21Cartan t i 2
  fun k ↦ v k - if k = i then dot else 0

private def d21RootFinset : Fin 4 → Finset (Fin 3 → ℤ)
  | 0 => {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
          ![1, 1, 0], ![-1, -1, 0], ![0, 1, 1], ![0, -1, -1], ![1, 0, 1], ![-1, 0, -1],
          ![1, 1, 1], ![-1, -1, -1]}
  | 1 => {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
          ![1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![-1, 0, -1], ![1, 1, 1], ![-1, -1, -1],
          ![2, 1, 1], ![-2, -1, -1]}
  | 2 => {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
          ![1, 1, 0], ![-1, -1, 0], ![0, 1, 1], ![0, -1, -1], ![1, 1, 1], ![-1, -1, -1],
          ![1, 2, 1], ![-1, -2, -1]}
  | 3 => {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
          ![0, 1, 1], ![0, -1, -1], ![1, 0, 1], ![-1, 0, -1], ![1, 1, 1], ![-1, -1, -1],
          ![1, 1, 2], ![-1, -1, -2]}

private lemma d21ReflVec_mem (t : Fin 4) (i : Fin 3) (v : Fin 3 → ℤ)
    (hv : v ∈ d21RootFinset (d21Trans t i)) :
    d21ReflVec t i v ∈ d21RootFinset t := by
  revert v hv; revert i; revert t; decide

private lemma d21Single_mem (t : Fin 4) (j : Fin 3) :
    ![if (0 : Fin 3) = j then (1 : ℤ) else 0,
      if (1 : Fin 3) = j then (1 : ℤ) else 0,
      if (2 : Fin 3) = j then (1 : ℤ) else 0] ∈ d21RootFinset t := by
  revert j; revert t; decide

private lemma coe_reflectVec_eq_d21ReflVec (t : Fin 4) (i : Fin 3) (v : Fin 3 →₀ ℤ) (k : Fin 3) :
    reflectVec i (d21Cartan t i) v k = d21ReflVec t i (fun a ↦ v a) k := by
  rw [reflectVec_apply]
  have hsum : v.sum (fun a s ↦ s * d21Cartan t i a) =
      v 0 * d21Cartan t i 0 + v 1 * d21Cartan t i 1 + v 2 * d21Cartan t i 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  rw [hsum]
  dsimp [d21ReflVec]
  by_cases hki : k = i
  · subst hki; simp
  · have hik : i ≠ k := Ne.symm hki
    simp [hki, hik]

private def d21Chamber {K : Type*} [Field K] (a b c : Kˣ) :
    Fin 4 → GeneralizedDynkinDiagram (Fin 3) Kˣ
  | 0 => mkCycle3 (-1) (-1) (-1) c a b
  | 1 => mkCycle3 (-1) c b c⁻¹ 1 b⁻¹
  | 2 => mkCycle3 c (-1) a c⁻¹ a⁻¹ 1
  | 3 => mkCycle3 b a (-1) 1 a⁻¹ b⁻¹

private lemma fin4_or (t : Fin 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  fin_cases t <;> simp

private lemma d21_cartan_and_step {K : Type*} [Field K] [CharZero K] {a b c : Kˣ}
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (habc : a * b * c = 1) (t : Fin 4) :
    let Q := (d21Chamber a b c t).toUpperBraiding
    (∀ k : Fin 3, Q k k ≠ 1) ∧
    (∀ i j : Fin 3, IsAdmissibleAt (valMatrix Q) i j ∧
      braidedCartanInt (valMatrix Q) i j = d21Cartan t i j) ∧
    (∀ i : Fin 3,
      IsTwistEquiv (reflMatrix Q i) (d21Chamber a b c (d21Trans t i)).toUpperBraiding) := by
  have hneg1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  have hainv : a⁻¹ ≠ 1 := inv_ne_one.mpr ha
  have hbinv : b⁻¹ ≠ 1 := inv_ne_one.mpr hb
  have hcinv : c⁻¹ ≠ 1 := inv_ne_one.mpr hc
  intro Q
  have hdiag : ∀ k : Fin 3, Q k k ≠ 1 := by
    intro k
    change (d21Chamber a b c t).toUpperBraiding k k ≠ 1
    rw [toUpperBraiding_apply_self]
    rcases fin4_or t with rfl | rfl | rfl | rfl <;>
      rcases fin3_or k with rfl | rfl | rfl <;>
      simp [d21Chamber, ha, hb, hc, hneg1]
  have hcart : ∀ i j : Fin 3, IsAdmissibleAt (valMatrix Q) i j ∧
      braidedCartanInt (valMatrix Q) i j = d21Cartan t i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine ⟨isAdmissibleAt_self _ i, ?_⟩
      rw [braidedCartanInt_self]
      rcases fin4_or t with rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;> rfl
    · have hm_eq : mutualBraiding Q i j = (d21Chamber a b c t).edgeLabel i j :=
        mutualBraiding_toUpperBraiding_of_ne _ hij
      have hd_eq : Q i i = (d21Chamber a b c t).vertexLabel i :=
        toUpperBraiding_apply_self _ i
      rcases fin4_or t with rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;>
        rcases fin3_or j with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hij
        | (refine cartan_neg_one_of_adj Q hij ?_ ?_;
           · rw [hm_eq]; simp [d21Chamber, ha, hb, hc, hainv, hbinv, hcinv]
           · rw [hd_eq, hm_eq]; simp [d21Chamber])
        | (refine cartan_zero_of_comm Q hij ?_;
           rw [hm_eq]; simp [d21Chamber])
  refine ⟨hdiag, hcart, fun i ↦ ?_⟩
  have hc_row : braidedCartanInt (valMatrix Q) i = d21Cartan t i :=
    funext fun j ↦ (hcart i j).2
  have hci : d21Cartan t i i = 2 := by
    rcases fin4_or t with rfl | rfl | rfl | rfl <;>
      rcases fin3_or i with rfl | rfl | rfl <;> rfl
  rw [← ofBraiding_eq_iff_isTwistEquiv, ofBraiding_toUpperBraiding]
  change ofBraiding (reflectBraiding i (braidedCartanInt (valMatrix Q) i) Q) =
    d21Chamber a b c (d21Trans t i)
  rw [hc_row]
  have hc_eq : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right habc
  ext u v
  · rw [ofBraiding_reflectBraiding_vertexLabel Q hci u, ofBraiding_toUpperBraiding]
    rcases fin4_or t with rfl | rfl | rfl | rfl <;>
      rcases fin3_or i with rfl | rfl | rfl <;>
      rcases fin3_or u with rfl | rfl | rfl <;>
      simp [d21Chamber, d21Cartan, d21Trans]
  · by_cases huv : u = v
    · subst huv; simp
    · rw [ofBraiding_reflectBraiding_edgeLabel_of_ne Q hci huv, ofBraiding_toUpperBraiding]
      (rcases fin4_or t with rfl | rfl | rfl | rfl <;>
        rcases fin3_or i with rfl | rfl | rfl <;>
        rcases fin3_or u with rfl | rfl | rfl <;>
        rcases fin3_or v with rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | simp [d21Chamber, d21Cartan, d21Trans, hc_eq]) <;>
        field_simp

/-- **Unconditional $D(2, 1; \alpha)$ Cycle Arithmeticity**: over any field `K` of characteristic
zero, whenever `q ≠ 1`, `r ≠ 1`, and `q * r ≠ 1`, the triangle diagram
`mkCycle3 (-1) (-1) (-1) q r (q * r)⁻¹` is arithmetic (proved under standard Lean axioms alone,
with $14$ real roots across four Weyl-groupoid chambers). -/
theorem isArithmetic_d21AlphaCycle {K : Type*} [Field K] [CharZero K] {q r : Kˣ}
    (hq : q ≠ 1) (hr : r ≠ 1) (hqr : q * r ≠ 1) :
    (mkCycle3 (-1) (-1) (-1) q r (q * r)⁻¹).IsArithmetic := by
  let a : Kˣ := r
  let b : Kˣ := (q * r)⁻¹
  let c : Kˣ := q
  have hb : b ≠ 1 := inv_ne_one.mpr hqr
  have habc : a * b * c = 1 := by
    dsimp [a, b, c]
    rw [mul_inv, mul_comm q⁻¹, ← mul_assoc, mul_inv_cancel r, one_mul, inv_mul_cancel q]
  change (d21Chamber a b c 0).IsArithmetic
  have hword : ∀ (w : List (Fin 3)) (t : Fin 4),
      ∃ t' : Fin 4,
        IsTwistEquiv (reflMatrixWord (d21Chamber a b c t).toUpperBraiding w)
          (d21Chamber a b c t').toUpperBraiding := by
    intro w
    induction w with
    | nil => intro t; exact ⟨t, IsTwistEquiv.refl _⟩
    | cons i w ih =>
      intro t
      have hstep := (d21_cartan_and_step hr hb hq habc t).2.2 i
      obtain ⟨t', ht'⟩ := ih (d21Trans t i)
      exact ⟨t', (hstep.reflMatrixWord w).trans ht'⟩
  rw [isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff]
  refine ⟨fun w i j ↦ ?_, fun w i ↦ ?_, ?_⟩
  · obtain ⟨t', ht'⟩ := hword w 0
    have hval : IsTwistEquiv
        (valMatrix (reflMatrixWord (d21Chamber a b c 0).toUpperBraiding w))
        (valMatrix (d21Chamber a b c t').toUpperBraiding) := by
      rw [isTwistEquiv_iff] at ht' ⊢
      exact ⟨fun k ↦ congrArg Units.val (ht'.1 k),
        fun k₁ k₂ ↦ by rw [mutualBraiding_valMatrix, mutualBraiding_valMatrix, ht'.2 k₁ k₂]⟩
    rw [hval.isAdmissibleAt_iff]
    exact ((d21_cartan_and_step hr hb hq habc t').2.1 i j).1
  · obtain ⟨t', ht'⟩ := hword w 0
    rw [(isTwistEquiv_iff.mp ht').1 i]
    exact (d21_cartan_and_step hr hb hq habc t').1 i
  · let rootSet0 : Finset (Fin 3 →₀ ℤ) :=
      (d21RootFinset 0).image Finsupp.equivFunOnFinite.symm
    refine rootSet0.finite_toSet.subset ?_
    intro v hv
    rcases mem_weylRealRoots_iff.mp hv with ⟨w, j, rfl⟩
    have hmem : ∀ (l : List (Fin 3)) (t : Fin 4) (q' : Matrix (Fin 3) (Fin 3) Kˣ),
        IsTwistEquiv q' (d21Chamber a b c t).toUpperBraiding →
        ∀ u : Fin 3 →₀ ℤ, (∀ s : Fin 4, (fun k ↦ u k) ∈ d21RootFinset s) →
        (fun k ↦ reflectVecWord q' l u k) ∈ d21RootFinset t := by
      intro l
      induction l with
      | nil => intro t _ _ u hu; exact hu t
      | cons i l ih =>
        intro t q' htw u hu
        have hstep := (d21_cartan_and_step hr hb hq habc t).2.2 i
        have htw_next := (htw.reflMatrix i).trans hstep
        have hu_next := ih (d21Trans t i) (reflMatrix q' i) htw_next u hu
        have hval : IsTwistEquiv (valMatrix q')
            (valMatrix (d21Chamber a b c t).toUpperBraiding) := by
          rw [isTwistEquiv_iff] at htw ⊢
          exact ⟨fun k ↦ congrArg Units.val (htw.1 k),
            fun k₁ k₂ ↦ by rw [mutualBraiding_valMatrix, mutualBraiding_valMatrix, htw.2 k₁ k₂]⟩
        have hc_eq : braidedCartanMatrix (valMatrix q') i = d21Cartan t i := by
          rw [congrFun hval.braidedCartanMatrix_eq i]
          exact funext fun k ↦ ((d21_cartan_and_step hr hb hq habc t).2.1 i k).2
        rw [reflectVecWord_cons, hc_eq]
        have hfn : (fun k ↦ reflectVec i (d21Cartan t i) (reflectVecWord (reflMatrix q' i) l u) k) =
            d21ReflVec t i (fun k ↦ reflectVecWord (reflMatrix q' i) l u k) :=
          funext (coe_reflectVec_eq_d21ReflVec t i _)
        rw [hfn]
        exact d21ReflVec_mem t i _ hu_next
    have hin : (fun k ↦ reflectVecWord (d21Chamber a b c 0).toUpperBraiding w
        (Finsupp.single j 1) k) ∈ d21RootFinset 0 := by
      refine hmem w 0 _ (IsTwistEquiv.refl _) (Finsupp.single j 1) fun s ↦ ?_
      have hsingle : (fun k : Fin 3 ↦ Finsupp.single j (1 : ℤ) k) =
          ![if (0 : Fin 3) = j then (1 : ℤ) else 0,
            if (1 : Fin 3) = j then (1 : ℤ) else 0,
            if (2 : Fin 3) = j then (1 : ℤ) else 0] := by
        ext k; rcases fin3_or k with rfl | rfl | rfl <;> simp [Finsupp.single_apply, eq_comm]
      rw [hsingle]
      exact d21Single_mem s j
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨fun k ↦ reflectVecWord (d21Chamber a b c 0).toUpperBraiding w (Finsupp.single j 1) k,
      hin, Finsupp.equivFunOnFinite.symm_apply_apply _⟩

/-- **Unconditional $D(2, 1; \alpha)$ Chain Arithmeticity**: over any field `K` of characteristic
zero, whenever `q ≠ 1`, `r ≠ 1`, and `q * r ≠ 1`, the chain diagram `mkChain3 q q⁻¹ (-1) r⁻¹ r`
(Row 9 of Heckenberger's Table 2, specializing at `r = q` with `q^2 ≠ 1` to Classical Type 5 at
rank 3) is unconditionally arithmetic under standard Lean axioms alone. -/
theorem isArithmetic_d21AlphaChain {K : Type*} [Field K] [CharZero K] {q r : Kˣ}
    (hq : q ≠ 1) (hr : r ≠ 1) (hqr : q * r ≠ 1) :
    (mkChain3 q q⁻¹ (-1) r⁻¹ r).IsArithmetic := by
  have hcyc := isArithmetic_d21AlphaCycle hq hr hqr
  have hb : (q * r)⁻¹ ≠ 1 := inv_ne_one.mpr hqr
  have habc : r * (q * r)⁻¹ * q = 1 := by
    rw [mul_inv, mul_comm q⁻¹, ← mul_assoc, mul_inv_cancel r, one_mul, inv_mul_cancel q]
  have hstep := (d21_cartan_and_step hr hb hq habc 0).2.2 1
  have heq2 : d21Chamber r (q * r)⁻¹ q 2 = mkChain3 q q⁻¹ (-1) r⁻¹ r := by
    dsimp [d21Chamber]
    exact mkCycle3_one_eq_mkChain3 q (-1) r q⁻¹ r⁻¹
  refine IsArithmetic.of_isWeylEquiv hcyc (isWeylEquiv_iff.mpr
    ⟨(d21Chamber r (q * r)⁻¹ q 0).toUpperBraiding, [1], ofBraiding_toUpperBraiding _, ?_⟩)
  rw [reflMatrixWord_cons, reflMatrixWord_nil]
  have hof : ofBraiding (reflMatrix (d21Chamber r (q * r)⁻¹ q 0).toUpperBraiding 1) =
      mkChain3 q q⁻¹ (-1) r⁻¹ r := by
    rw [← heq2, ← ofBraiding_toUpperBraiding (d21Chamber r (q * r)⁻¹ q 2)]
    exact ofBraiding_eq_iff_isTwistEquiv.mpr hstep
  rw [hof]
  exact IsIso.refl _

end UnconditionalD21Alpha

/-! ### 4. Rank-three quasi-affine chain/cycle gluing over Heckenberger's Table 1 -/

section GluingOverRankTwo

/-- Exact rank-three quasi-affine criterion for a connected two-edge chain
`mkChain3 d₀ e₀₁ d₁ e₁₂ d₂` (`e₀₁ ≠ 1`, `e₁₂ ≠ 1`): both adjacent rank-two sub-diagrams belong to
Heckenberger's Table 1 (`IsHeckenbergerRankTwoGDD`), and the chain itself is non-arithmetic. -/
theorem isQuasiAffine_mkChain3_iff_not_isArithmetic {K : Type*} [Field K] [CharZero K]
    {d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ} (h01 : e₀₁ ≠ 1) (h12 : e₁₂ ≠ 1) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsQuasiAffine ↔
      ¬ (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsArithmetic ∧
        IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
        IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) := by
  have hconn : (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsConnected :=
    (isConnected_mkChain3_iff d₀ e₀₁ d₁ e₁₂ d₂).mpr ⟨h01, h12⟩
  have hc01 : (mkFin2 d₀ e₀₁ d₁).IsConnected := (isConnected_mkFin2_iff d₀ e₀₁ d₁).mpr h01
  have hc12 : (mkFin2 d₁ e₁₂ d₂).IsConnected := (isConnected_mkFin2_iff d₁ e₁₂ d₂).mpr h12
  rw [isQuasiAffine_fin_succ_iff (by decide : 1 ≤ 2)]
  constructor
  · rintro ⟨_, hna, hom⟩
    have ha0 : (mkFin2 d₁ e₁₂ d₂).IsArithmetic := by simpa using hom 0
    have ha2 : (mkFin2 d₀ e₀₁ d₁).IsArithmetic := by simpa using hom 2
    exact ⟨hna, (heckenberger_rankTwo_isArithmetic_iff _ hc01).mp ha2,
      (heckenberger_rankTwo_isArithmetic_iff _ hc12).mp ha0⟩
  · rintro ⟨hna, ht01, ht12⟩
    have ha2 := (heckenberger_rankTwo_isArithmetic_iff _ hc01).mpr ht01
    have ha0 := (heckenberger_rankTwo_isArithmetic_iff _ hc12).mpr ht12
    have hd0 : d₀ ≠ 1 := by simpa using ha2.vertexLabel_ne_one 0
    have hd2 : d₂ ≠ 1 := by simpa using ha0.vertexLabel_ne_one 1
    refine ⟨hconn, hna, fun k ↦ ?_⟩
    rcases fin3_or k with rfl | rfl | rfl
    · simpa using ha0
    · simpa using (isArithmetic_mkFin2_one_iff d₀ d₂).mpr ⟨hd0, hd2⟩
    · simpa using ha2

/-- Exact rank-three quasi-affine criterion for a three-edge cycle
`mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂` (`e₀₁ ≠ 1`, `e₁₂ ≠ 1`, `e₀₂ ≠ 1`): all three rank-two edge
sub-diagrams belong to Heckenberger's Table 1 (`IsHeckenbergerRankTwoGDD`), and the cycle itself is
non-arithmetic. -/
theorem isQuasiAffine_mkCycle3_iff_not_isArithmetic {K : Type*} [Field K] [CharZero K]
    {d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ} (h01 : e₀₁ ≠ 1) (h12 : e₁₂ ≠ 1) (h02 : e₀₂ ≠ 1) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).IsQuasiAffine ↔
      ¬ (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).IsArithmetic ∧
        IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
        IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) ∧
        IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₂ d₂) := by
  have hconn : (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).IsConnected :=
    isConnected_mkCycle3_of_ne_one h01 h12
  have hc01 : (mkFin2 d₀ e₀₁ d₁).IsConnected := (isConnected_mkFin2_iff d₀ e₀₁ d₁).mpr h01
  have hc12 : (mkFin2 d₁ e₁₂ d₂).IsConnected := (isConnected_mkFin2_iff d₁ e₁₂ d₂).mpr h12
  have hc02 : (mkFin2 d₀ e₀₂ d₂).IsConnected := (isConnected_mkFin2_iff d₀ e₀₂ d₂).mpr h02
  rw [isQuasiAffine_fin_succ_iff (by decide : 1 ≤ 2)]
  constructor
  · rintro ⟨_, hna, hom⟩
    exact ⟨hna,
      (heckenberger_rankTwo_isArithmetic_iff _ hc01).mp (by simpa using hom 2),
      (heckenberger_rankTwo_isArithmetic_iff _ hc12).mp (by simpa using hom 0),
      (heckenberger_rankTwo_isArithmetic_iff _ hc02).mp (by simpa using hom 1)⟩
  · rintro ⟨hna, ht01, ht12, ht02⟩
    refine ⟨hconn, hna, fun k ↦ ?_⟩
    rcases fin3_or k with rfl | rfl | rfl
    · simpa using (heckenberger_rankTwo_isArithmetic_iff _ hc12).mpr ht12
    · simpa using (heckenberger_rankTwo_isArithmetic_iff _ hc02).mpr ht02
    · simpa using (heckenberger_rankTwo_isArithmetic_iff _ hc01).mpr ht01

/-- A rank-three generalized Dynkin diagram `D` on `Fin 3` is a *Table-1 glued chain* when `D` is
isomorphic to a connected two-edge chain `mkChain3 d₀ e₀₁ d₁ e₁₂ d₂` (`e₀₁ ≠ 1`, `e₁₂ ≠ 1`) whose
two consecutive rank-two sub-diagrams belong to Heckenberger's Table 1
(`IsHeckenbergerRankTwoGDD`). -/
def IsTableA1GluedChain {K : Type*} [CommRing K]
    (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ,
    e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧
      IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
      IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) ∧
      D.IsIso (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂)

theorem isTableA1GluedChain_def {K : Type*} [CommRing K]
    (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA1GluedChain D =
      ∃ d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) ∧
          D.IsIso (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂) := by rfl

theorem isTableA1GluedChain_iff {K : Type*} [CommRing K]
    {D : GeneralizedDynkinDiagram (Fin 3) Kˣ} :
    IsTableA1GluedChain D ↔
      ∃ d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) ∧
          D.IsIso (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂) := by rfl

/-- A rank-three generalized Dynkin diagram `D` on `Fin 3` is a *Table-1 glued cycle* when `D` is
isomorphic to a three-edge cycle `mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂` (`e₀₁ ≠ 1`, `e₁₂ ≠ 1`, `e₀₂ ≠ 1`)
whose three rank-two edge sub-diagrams belong to Heckenberger's Table 1
(`IsHeckenbergerRankTwoGDD`). -/
def IsTableA1GluedCycle {K : Type*} [CommRing K]
    (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ,
    e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧ e₀₂ ≠ 1 ∧
      IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
      IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) ∧
      IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₂ d₂) ∧
      D.IsIso (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)

theorem isTableA1GluedCycle_def {K : Type*} [CommRing K]
    (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA1GluedCycle D =
      ∃ d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧ e₀₂ ≠ 1 ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₂ d₂) ∧
          D.IsIso (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂) := by rfl

theorem isTableA1GluedCycle_iff {K : Type*} [CommRing K]
    {D : GeneralizedDynkinDiagram (Fin 3) Kˣ} :
    IsTableA1GluedCycle D ↔
      ∃ d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧ e₀₂ ≠ 1 ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₁ d₁) ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₁ e₁₂ d₂) ∧
          IsHeckenbergerRankTwoGDD (mkFin2 d₀ e₀₂ d₂) ∧
          D.IsIso (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂) := by rfl

/-- Table-1 glued chains and Table-1 glued cycles are mutually exclusive up to diagram
isomorphism. -/
theorem not_isTableA1GluedChain_and_cycle {K : Type*} [CommRing K]
    (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    ¬ (IsTableA1GluedChain D ∧ IsTableA1GluedCycle D) := by
  rintro ⟨⟨d₀, e₀₁, d₁, e₁₂, d₂, _, _, _, _, hiso1⟩,
    ⟨c₀, c₁, c₂, f₀₁, f₁₂, f₀₂, hf01, hf12, hf02, _, _, _, hiso2⟩⟩
  exact not_isIso_mkChain3_mkCycle3 hf01 hf12 hf02 (hiso1.symm.trans hiso2)

/-- Every rank-three generalized Dynkin diagram glued as a Table-1 chain or Table-1 cycle is
connected. -/
theorem isConnected_of_tableA1Glued {K : Type*} [CommRing K]
    {D : GeneralizedDynkinDiagram (Fin 3) Kˣ}
    (h : IsTableA1GluedChain D ∨ IsTableA1GluedCycle D) : D.IsConnected := by
  rw [isConnected_fin3_iff_chain_or_cycle]
  rcases h with ⟨d₀, e₀₁, d₁, e₁₂, d₂, h01, h12, _, _, hiso⟩ |
    ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, h01, h12, h02, _, _, _, hiso⟩
  · exact Or.inl ⟨d₀, e₀₁, d₁, e₁₂, d₂, h01, h12, hiso⟩
  · exact Or.inr ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, h01, h12, h02, hiso⟩

/-- Unconditional inhabitedness witness under standard Lean axioms: for every `q ≠ 1` in a field
`K`, the Drinfeld–Jimbo $A_3$ chain `mkChain3 q q⁻¹ q q⁻¹ q` satisfies `IsTableA1GluedChain` and
the affine $\widetilde{A}_2^{(1)}$ cycle `mkCycle3 q q q q⁻¹ q⁻¹ q⁻¹` satisfies
`IsTableA1GluedCycle`. -/
theorem isTableA1GluedChain_and_cycle_drinfeldJimbo
    {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) :
    IsTableA1GluedChain (mkChain3 q q⁻¹ q q⁻¹ q) ∧
      IsTableA1GluedCycle (mkCycle3 q q q q⁻¹ q⁻¹ q⁻¹) := by
  have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  have ht : IsHeckenbergerRankTwoGDD (mkFin2 q q⁻¹ q) := by
    rw [← drinfeldJimboA2GDD_def]
    exact (drinfeldJimboA2_arithmetic_and_rankTwo_table hq).2.2
  exact ⟨⟨q, q⁻¹, q, q⁻¹, q, hqi, hqi, ht, ht, IsIso.refl _⟩,
    ⟨q, q, q, q⁻¹, q⁻¹, q⁻¹, hqi, hqi, hqi, ht, ht, ht, IsIso.refl _⟩⟩

/-- Gluing characterization of rank-three quasi-affine generalized Dynkin diagrams over
Heckenberger's Table 1 in characteristic zero: `D` on `Fin 3` is quasi-affine if and only if `D` is
non-arithmetic and is either a Table-1 glued chain or a Table-1 glued cycle. -/
theorem isQuasiAffine_fin3_gluing_iff_not_isArithmetic {K : Type*} [Field K] [CharZero K]
    (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    D.IsQuasiAffine ↔
      ¬ D.IsArithmetic ∧ (IsTableA1GluedChain D ∨ IsTableA1GluedCycle D) := by
  constructor
  · intro hqa
    have hconn : D.IsConnected := (isQuasiAffine_iff.mp hqa).2.1
    have hna : ¬ D.IsArithmetic := (isQuasiAffine_iff.mp hqa).2.2.1
    refine ⟨hna, ?_⟩
    rcases (isConnected_fin3_iff_chain_or_cycle D).mp hconn with
        ⟨d₀, e₀₁, d₁, e₁₂, d₂, h01, h12, hiso⟩ |
        ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, h01, h12, h02, hiso⟩
    · have hqa_ch := (isQuasiAffine_mkChain3_iff_not_isArithmetic h01 h12).mp
        (hiso.isQuasiAffine_iff.mp hqa)
      exact Or.inl ⟨d₀, e₀₁, d₁, e₁₂, d₂, h01, h12, hqa_ch.2.1, hqa_ch.2.2, hiso⟩
    · have hqa_cy := (isQuasiAffine_mkCycle3_iff_not_isArithmetic h01 h12 h02).mp
        (hiso.isQuasiAffine_iff.mp hqa)
      exact Or.inr ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, h01, h12, h02,
        hqa_cy.2.1, hqa_cy.2.2.1, hqa_cy.2.2.2, hiso⟩
  · rintro ⟨hna, ⟨d₀, e₀₁, d₁, e₁₂, d₂, h01, h12, ht01, ht12, hiso⟩ |
        ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, h01, h12, h02, ht01, ht12, ht02, hiso⟩⟩
    · have hna' : ¬ (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsArithmetic :=
        fun h ↦ hna (hiso.isArithmetic_iff.mpr h)
      exact hiso.isQuasiAffine_iff.mpr
        ((isQuasiAffine_mkChain3_iff_not_isArithmetic h01 h12).mpr ⟨hna', ht01, ht12⟩)
    · have hna' : ¬ (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).IsArithmetic :=
        fun h ↦ hna (hiso.isArithmetic_iff.mpr h)
      exact hiso.isQuasiAffine_iff.mpr
        ((isQuasiAffine_mkCycle3_iff_not_isArithmetic h01 h12 h02).mpr ⟨hna', ht01, ht12, ht02⟩)

/-- Combined Table 1 and Table 2 gluing characterization of rank-three quasi-affine generalized
Dynkin diagrams in characteristic zero: `D` on `Fin 3` is quasi-affine if and only if `D` does not
belong to Heckenberger's rank-three Table 2 (`IsHeckenbergerRankThreeGDD`) and is either a Table-1
glued chain or a Table-1 glued cycle. -/
@[megatheorem_corollary]
theorem isQuasiAffine_fin3_gluing_iff_not_rankThreeGDD
    {K : Type*} [Field K] [CharZero K] (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    D.IsQuasiAffine ↔
      ¬ IsHeckenbergerRankThreeGDD D ∧ (IsTableA1GluedChain D ∨ IsTableA1GluedCycle D) := by
  rw [isQuasiAffine_fin3_gluing_iff_not_isArithmetic, and_comm]
  refine (and_congr_right fun hgl ↦ not_congr ?_).trans and_comm
  exact heckenberger_rankThree_isArithmetic_iff D (isConnected_of_tableA1Glued hgl)

/-- Unconditional base-case witness under standard Lean axioms alone: for every `q ≠ 1` over a
field of characteristic zero, `simpleChainGDD 3 q ∅` is connected, arithmetic, and belongs to
Classical Type 7 (`IsClassicalType1To7`). -/
theorem simpleChainGDD_three_isConnected_and_isArithmetic
    {K : Type*} [Field K] [CharZero K] {q : Kˣ} (hq : q ≠ 1) :
    (simpleChainGDD 3 q ∅).IsConnected ∧
      (simpleChainGDD 3 q ∅).IsArithmetic ∧
      IsClassicalType1To7 (simpleChainGDD 3 q ∅) := by
  have hqinv : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  refine ⟨connected_of_adj01_adj12 ?_ ?_, isArithmetic_simpleChainGDD_three hq ∅, ?_⟩
  · rw [simpleChainGDD_edgeLabel_succ q ∅ rfl]; simpa using hqinv
  · rw [simpleChainGDD_edgeLabel_succ q ∅ rfl]; simpa using hqinv
  · rw [isClassicalType1To7_iff, isClassicalType7_def]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, q⁻¹, ∅, hqinv, ?_⟩)))))
    rw [inv_inv]
    exact IsIso.refl _

end GluingOverRankTwo

end GeneralizedDynkinDiagram

end PaperLib.NicholsAlgebra
