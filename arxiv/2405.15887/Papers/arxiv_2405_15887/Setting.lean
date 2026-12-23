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

public import Papers.arxiv_2405_15887.Core.Exposure.Exposure
public import Papers.arxiv_2405_15887.Statistics.DesignBased.FairCoinCount
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Setting of Thiyageswaran, McCormick, and Brennan

The fractional-exposure model and the threshold-`h` Horvitz-Thompson estimator of
arXiv:2405.15887v2, §§2–4.

## Main definitions

* `expo G z i`: the fraction `eᵢ` of `i`'s neighbors treated under `z` (`i` excluded).
* `outcome`: the potential outcomes of eq. (1), `yᵢ = α + g(zᵢ) + f(eᵢ) + εᵢ`; `linOutcome`:
  the linear model (3), `α + βᵢ zᵢ + γᵢ eᵢ + εᵢ`.
* `treatEvt G h`, `ctrlEvt G h`: the events `{zᵢ = 1, eᵢ ≥ h}` and `{zᵢ = 0, eᵢ ≤ 1 − h}`.
* `htH`: the estimator `τ̂_h` of eq. (7), Core's `htExp` with these two events.
* `mse`, `IsMSEOptimal`: the mean squared error `Bias² + Var` of `τ̂_h` and the threshold of eq.
  (9).
* `Positivity`, `BoundedVariationPsi`, `BoundedFirstOrder`: Assumptions 1, 2 and 3.
* `powerCycle n k`: the `k`-th power of the `n`-cycle.

## Main results

* `E_htExp_eq`: the expectation of the exposure HT estimator for arbitrary outcomes.
* `gate_linOutcome`: eq. (4)–(6), `τ = (1/n) ∑ᵢ (βᵢ + γᵢ)` under the linear model.
* `card_powerCycle_N`: for `n ≥ 2k + 1` every node of `powerCycle n k` has `2k` neighbors.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

namespace TMB

variable {U : Type*} [DecidableEq U]

/-- The exposure `eᵢ` of unit `i` under an assignment on a
graph: the fraction of its neighbors that are treated, `i` itself excluded. The paper does not
define it for a unit with no neighbors; here it is `0` there, and results that need neighbors
assume them. -/ noncomputable def expo (G : Graph U) (z : U → Bool) (i : U) : ℝ :=
  (nbrCount G true z i : ℝ) / G.deg i

/-- **Eq. (1).** The potential outcomes `yᵢ(Z) = α + g(zᵢ) + f(eᵢ) + εᵢ` on a
graph, with a constant `α`, a treatment effect `g`, an exposure
effect `f` and fixed residuals `εᵢ`. -/
noncomputable def outcome (G : Graph U) (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) :
    U → (U → Bool) → ℝ :=
  fun i z => α + g (z i) + f (expo G z i) + ε i

/-- **Eq. (3).** The linear potential outcomes `α + βᵢ zᵢ + γᵢ eᵢ + εᵢ` on a
graph, with coefficients and fixed residuals. -/
noncomputable def linOutcome (G : Graph U) (α : ℝ) (β γ ε : U → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => α + β i * (if z i then 1 else 0) + γ i * expo G z i + ε i

/-- The treated exposure event `{zᵢ = 1, eᵢ ≥ h}` at threshold `h`. -/
def treatEvt (G : Graph U) (h : ℝ) (i : U) (z : U → Bool) : Prop :=
  z i = true ∧ h ≤ expo G z i

/-- The control exposure event `{zᵢ = 0, eᵢ ≤ 1 − h}` at threshold `h`. -/
def ctrlEvt (G : Graph U) (h : ℝ) (i : U) (z : U → Bool) : Prop :=
  z i = false ∧ expo G z i ≤ 1 - h

noncomputable instance (G : Graph U) (h : ℝ) (i : U) : DecidablePred (treatEvt G h i) :=
  fun _ => Classical.dec _

noncomputable instance (G : Graph U) (h : ℝ) (i : U) : DecidablePred (ctrlEvt G h i) :=
  fun _ => Classical.dec _

variable [Fintype U] {Ω : Type*} [Fintype Ω]

/-- **Eq. (7).** The Horvitz-Thompson estimator at threshold `h`,
`τ̂_h = (1/n) ∑ᵢ 1{zᵢ = 1, eᵢ ≥ h} Yᵢ/P{zᵢ = 1, eᵢ ≥ h} − (1/n) ∑ᵢ 1{zᵢ = 0, eᵢ ≤ 1 − h}
Yᵢ/P{zᵢ = 0, eᵢ ≤ 1 − h}`, for a design, the unit assignment it induces,
a graph, a threshold and potential outcomes. -/
noncomputable def htH (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (h : ℝ)
    (μ : U → (U → Bool) → ℝ) : Ω → ℝ :=
  htExp D a (treatEvt G h) (ctrlEvt G h) μ

/-- **Eq. (4).** The average treatment effect
`τ = (1/n) ∑ᵢ Yᵢ(1, 1) − (1/n) ∑ᵢ Yᵢ(0, 0)` of potential outcomes: everyone treated
against no one treated. -/
noncomputable abbrev ate (μ : U → (U → Bool) → ℝ) : ℝ := gate μ

/-- The mean squared error `Bias(τ̂_h)² + Var(τ̂_h)` of the threshold-`h` HT estimator under the
design. -/
noncomputable def mse (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (μ : U → (U → Bool) → ℝ) (h : ℝ) : ℝ :=
  (D.E (htH D a G h μ) - ate μ) ^ 2 + D.Var (htH D a G h μ)

/-- **Eq. (9).** The threshold `h*` minimizes the mean squared error of `τ̂_h` over the finite set
`H` of candidate thresholds. -/
def IsMSEOptimal (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (μ : U → (U → Bool) → ℝ) (H : Finset ℝ) (hs : ℝ) : Prop :=
  hs ∈ H ∧ ∀ h ∈ H, mse D a G μ hs ≤ mse D a G μ h

/-- **Assumption 1 (Positivity).** Each unit has both assignments with positive
probability under the design and its unit assignment. -/
def Positivity (D : FiniteDesign Ω) (a : Ω → U → Bool) : Prop :=
  ∀ i r, 0 < D.Pr (fun ω => a ω i = r)

/-- **Assumption 2.** The treatment-exposure function `ψ(z, e)` has bounded
variation: for each `z`, `e ↦ ψ(z, e)` has bounded variation on `[0, 1]`. -/
def BoundedVariationPsi (ψ : Bool → ℝ → ℝ) : Prop :=
  ∀ z, BoundedVariationOn (ψ z) (Set.Icc 0 1)

/-- **Assumption 3 (Bounded first-order interactions).** Along a sequence of
graphs on populations, the closed neighborhoods `B₁(i)` have bounded
size: `|B₁(i)| = O(1)` uniformly in `n` and `i`. -/
def BoundedFirstOrder (V : ℕ → Type*) [∀ n, DecidableEq (V n)] (G : ∀ n, Graph (V n)) : Prop :=
  ∃ C : ℕ, ∀ n (i : V n), ((G n).cnbhd i).card ≤ C

omit [DecidableEq U] in
/-- The expectation of the exposure HT estimator for any outcomes:
`(1/n) ∑ᵢ (E[1{σ¹ᵢ} Yᵢ]/π¹ᵢ − E[1{σ⁰ᵢ} Yᵢ]/π⁰ᵢ)`, with no specification assumption. -/
theorem E_htExp_eq (D : FiniteDesign Ω) (a : Ω → U → Bool) (σ1 σ0 : U → (U → Bool) → Prop)
    [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)] (μ : U → (U → Bool) → ℝ) :
    D.E (htExp D a σ1 σ0 μ) = (1 / (Fintype.card U : ℝ)) * ∑ i,
      (D.E (fun ω => expInd a σ1 i ω * μ i (a ω)) / expProb D a σ1 i
        - D.E (fun ω => expInd a σ0 i ω * μ i (a ω)) / expProb D a σ0 i) := by
  unfold htExp
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have : (fun ω => (expInd a σ1 i ω / expProb D a σ1 i - expInd a σ0 i ω / expProb D a σ0 i)
      * μ i (a ω)) = fun ω => expInd a σ1 i ω * μ i (a ω) * (expProb D a σ1 i)⁻¹
        - expInd a σ0 i ω * μ i (a ω) * (expProb D a σ0 i)⁻¹ := by
    funext ω; ring
  rw [this, FiniteDesign.E_sub, FiniteDesign.E_mul_const, FiniteDesign.E_mul_const,
    div_eq_mul_inv, div_eq_mul_inv]

/-- **Eqs. (4)–(6).** Under the linear model on a graph where every unit has a
neighbor, `τ = (1/n) ∑ᵢ (βᵢ + γᵢ)`. -/
theorem gate_linOutcome (G : Graph U) (hdeg : ∀ i, 0 < G.deg i) (α : ℝ) (β γ ε : U → ℝ) :
    ate (linOutcome G α β γ ε) = (1 / (Fintype.card U : ℝ)) * ∑ i, (β i + γ i) := by
  unfold ate gate linOutcome expo
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h1 : nbrCount G true (fun _ => true) i = G.deg i := by
    unfold nbrCount Graph.deg; simp
  have h0 : nbrCount G true (fun _ => false) i = 0 := by
    unfold nbrCount; simp
  have hd : (G.deg i : ℝ) ≠ 0 := by exact_mod_cast (hdeg i).ne'
  simp only [h1, h0, ite_true, Bool.false_eq_true, ite_false, Nat.cast_zero, zero_div,
    div_self hd]
  ring

/-! ### The `k`-th power of the cycle -/

/-- The `k`-th power of the `n`-cycle (§2.1): node `j ≠ i` is a neighbor of `i` when
`j − i` or `i − j` (mod `n`) is at most `k`, for `n` nodes. For `n ≥ 2k + 1`
each node has its `2k` nearest nodes as neighbors (`card_powerCycle_N`). -/
def powerCycle (n k : ℕ) : Graph (Fin n) where
  N i := univ.filter fun j => j ≠ i ∧ (((j - i : Fin n) : ℕ) ≤ k ∨ ((i - j : Fin n) : ℕ) ≤ k)
  symm i j := by
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, h2.symm⟩
  irrefl i := by simp

lemma val_sub_fin {n : ℕ} (a b : Fin n) :
    ((a - b : Fin n) : ℕ) = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  rw [Fin.val_sub]
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- For `n ≥ 2k + 1`, every node of the `k`-th power cycle has `2k`
neighbors. -/
theorem card_powerCycle_N {n k : ℕ} (hn : 2 * k + 1 ≤ n) (i : Fin n) :
    ((powerCycle n k).N i).card = 2 * k := by
  have : NeZero n := ⟨by omega⟩
  let Q : Fin n → Prop := fun d => d.val ≠ 0 ∧ (d.val ≤ k ∨ n - d.val ≤ k)
  have hmem : ∀ j, j ∈ (powerCycle n k).N i ↔ Q (j - i) := by
    intro j
    simp only [powerCycle, mem_filter, mem_univ, true_and, Q]
    rw [val_sub_fin, val_sub_fin]
    have hj := j.isLt; have hi := i.isLt
    have : j ≠ i ↔ j.val ≠ i.val := ⟨fun h e => h (Fin.ext e), fun h e => h (congrArg _ e)⟩
    rw [this]
    split_ifs <;> omega
  have h1 : (powerCycle n k).N i = (univ.filter Q).map (Equiv.addRight i).toEmbedding := by
    ext j
    rw [hmem, mem_map]
    constructor
    · intro hj
      exact ⟨j - i, by simpa using hj, by simp⟩
    · rintro ⟨d, hd, rfl⟩
      simpa using hd
  have h2 : (univ.filter Q).map Fin.valEmbedding = Icc 1 k ∪ Icc (n - k) (n - 1) := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_union,
      mem_Icc, Q]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have := d.isLt
      omega
    · intro hv
      exact ⟨⟨v, by omega⟩, by simp only; omega, rfl⟩
  rw [h1, card_map, ← card_map Fin.valEmbedding, h2, card_union_of_disjoint, Nat.card_Icc,
    Nat.card_Icc]
  · omega
  · rw [disjoint_left]
    intro v hv hv'
    simp only [mem_Icc] at hv hv'
    omega

end TMB

end Papers.arxiv_2405_15887
