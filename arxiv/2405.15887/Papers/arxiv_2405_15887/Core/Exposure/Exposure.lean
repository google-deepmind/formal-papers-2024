/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Tyler McCormick,
   Jennifer Brennan, "Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the
   Average Treatment Effect in experiments with network interference", arXiv:2405.15887 (v2),
   https://arxiv.org/abs/2405.15887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15887.Core.Estimator

/-!
# Exposure conditions and the Horvitz–Thompson estimator

The estimator `(1/n) ∑ᵢ Yᵢ (1[σ¹ᵢ]/π¹ᵢ − 1[σ⁰ᵢ]/π⁰ᵢ)` for arbitrary exposure conditions `σ¹`, `σ⁰`
and any finite design, with closed neighborhoods (`Graph.cnbhd`), degrees (`Graph.deg`) and counts
of treated neighbors (`nbrCount`).
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

variable {U : Type*} [DecidableEq U]

namespace Graph

variable (G : Graph U)

/-- For a graph and a unit, the closed neighborhood `{i} ∪ N i`,
the ball `B₁(i)` of Assumption 3. -/
def cnbhd (i : U) : Finset U := insert i (G.N i)

/-- For a graph and a unit, the degree `|N i|` (unclamped). -/
def deg (i : U) : ℕ := (G.N i).card

end Graph

/-! ### Counts of neighbors -/

/-- For a graph, a condition, an assignment and a unit,
the number of `i`'s neighbors that receive condition `x`. -/
def nbrCount (G : Graph U) (x : Bool) (z : U → Bool) (i : U) : ℕ :=
  ((G.N i).filter (fun j => z j = x)).card

/-! ### The HT estimator under an exposure model -/

variable [Fintype U] {Ω : Type*} [Fintype Ω]

/-- For a design, the unit-level assignment it induces, exposure
conditions and a unit, the exposure probability `πᵢ = Pr(Z ∈ σᵢ)`. -/
noncomputable def expProb (D : FiniteDesign Ω) (a : Ω → U → Bool) (σ : U → (U → Bool) → Prop)
    [∀ i, DecidablePred (σ i)] (i : U) : ℝ :=
  D.Pr (fun ω => σ i (a ω))

/-- The indicator of unit `i` being in its exposure condition under
the assignment map. -/
def expInd (a : Ω → U → Bool) (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    (i : U) : Ω → ℝ :=
  FiniteDesign.ind (fun ω => σ i (a ω))

/-- The HT estimator of the global effect under an exposure model, used for eq. (7):
`τ̂ = (1/n) ∑ᵢ Yᵢ(Z) (1[Z ∈ σ¹ᵢ]/π¹ᵢ − 1[Z ∈ σ⁰ᵢ]/π⁰ᵢ)`, for a design, the
unit-level assignment, exposure conditions to treatment and control and
potential outcomes. -/
noncomputable def htExp (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (σ1 σ0 : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)]
    (μ : U → (U → Bool) → ℝ) (ω : Ω) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i,
    (expInd a σ1 i ω / expProb D a σ1 i - expInd a σ0 i ω / expProb D a σ0 i) * μ i (a ω)

section HT

variable (D : FiniteDesign Ω) (a : Ω → U → Bool) (σ1 σ0 : U → (U → Bool) → Prop)
  [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)]

end HT

end Papers.arxiv_2405_15887
