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

public import Papers.arxiv_2405_15887.SelectionRate

/-!
# Theorem 1 and Corollary 1

The two inequalities of Theorem 1 and of Corollary 1, for unit-level and cluster-level Bernoulli
randomization, under Assumptions 1 to 3.

## Reading of the statements

* `M*(h)` is the true mean squared error of `τ̂_h` under the best average linear fit (§4), and
  `M**(h)` the true mean squared error.
* The constants `c` and `C` do not depend on the population, the graph, the residuals, the
  candidate thresholds or the gap. They depend on `p`, on the degree or cluster bounds of Assumption
  3, on the outcome function, and on the bound on the residuals.
* The events are `|M̂(h) − M*(h)| ≥ Δ/2`, which contain the printed strict events.
* The third term of the maximum enters with arbitrary values of its parameters `A_{n,2}`, `M_{n,2}`
  and `C`: the bound already holds with the first two terms.

## Main definitions

* `selectionBound`: the right side of the bounds, a maximum of three exponentials.
* `crossEdges G c k`: the number of edges from cluster `k` to other clusters.

## Main results

* `theorem1_unit`, `theorem1_cluster`: Theorem 1.
* `corollary1_unit`, `corollary1_cluster`: Corollary 1.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

universe u v

namespace TMB

/-- The right side of Theorem 1 (`δt = 0`) and Corollary 1 (`δt = δ̃`):
`3D max{exp(−(Δ/8 − δ̃) n p(1−p)/(c d) + 1), exp(−(Δ²/(16U)² − δ̃) n p(1−p)/(c d) + 1),
6 exp(−C n (Δ/4 − c d²/n − δ̃)/(√A + √((Δ/4 − c d²/n − δ̃) M)))}`, with `d` the maximum degree
`d_max` or the cluster analogue `s_max`. -/
noncomputable def selectionBound (Dc Δ U₀ δt n p c C d A M : ℝ) : ℝ :=
  3 * Dc * max (max (Real.exp (-((Δ / 8 - δt) * n * (p * (1 - p)) / (c * d)) + 1))
      (Real.exp (-((Δ ^ 2 / (16 * U₀) ^ 2 - δt) * n * (p * (1 - p)) / (c * d)) + 1)))
    (6 * Real.exp (-(C * n * (Δ / 4 - c * d ^ 2 / n - δt)
      / (Real.sqrt A + Real.sqrt ((Δ / 4 - c * d ^ 2 / n - δt) * M)))))

/-- The number of edges from cluster `k` to other clusters. -/
def crossEdges {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C] (G : Graph U)
    (c : U → C) (k : C) : ℕ :=
  (univ.filter fun x : U × U => c x.1 = k ∧ x.2 ∈ G.N x.1 ∧ c x.2 ≠ k).card

/-! ### Locality of the two designs -/

section Locality

variable {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C]

/-- Under unit-level randomization a unit reads the coins of its closed neighborhood. -/
lemma isLocal_unit (G : Graph U) {d : ℕ} (hdeg : ∀ i, 0 < G.deg i) (hd : ∀ i, G.deg i ≤ d) :
    IsLocal G (id : U → U) (d + 1) (d + 1) where
  deg_pos := hdeg
  reads_card i := by
    unfold reads Graph.cnbhd
    rw [image_id]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (hd i))
  readers_card k := by
    have : readers (reads G id) k = insert k (G.N k) := by
      ext i
      simp only [readers, reads, Graph.cnbhd, image_id, mem_filter, mem_univ, true_and, mem_insert,
        G.symm k i]
      rw [eq_comm]
    rw [this]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (hd k))

/-- Under cluster-level randomization with clusters of at most `κ` units and fewer than `sm` edges
out of each cluster, a unit reads at most `sm` coins and a coin is read by at most `κ + sm`
units. -/
lemma isLocal_cluster (G : Graph U) (c : U → C) {κ sm : ℕ} (hdeg : ∀ i, 0 < G.deg i)
    (hκ : ∀ k, (univ.filter fun i => c i = k).card ≤ κ) (hsm : ∀ k, crossEdges G c k + 1 ≤ sm) :
    IsLocal G c sm (κ + sm) where
  deg_pos := hdeg
  reads_card i := by
    have h1 : reads G c i ⊆ insert (c i) (((G.N i).filter fun j => c j ≠ c i).image c) := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      by_cases hc : c j = c i
      · rw [hc]; exact mem_insert_self _ _
      · rcases mem_insert.mp hj with rfl | hj
        · exact absurd rfl hc
        · exact mem_insert_of_mem (mem_image_of_mem c (mem_filter.mpr ⟨hj, hc⟩))
    have h2 : ((G.N i).filter fun j => c j ≠ c i).card ≤ crossEdges G c (c i) := by
      refine card_le_card_of_injOn (fun j => (i, j)) (fun j hj => ?_) fun j _ j' _ h =>
        (Prod.ext_iff.mp h).2
      have := mem_filter.mp hj
      simp [this.1, this.2]
    calc (reads G c i).card ≤ (((G.N i).filter fun j => c j ≠ c i).image c).card + 1 :=
          (card_le_card h1).trans (card_insert_le _ _)
      _ ≤ crossEdges G c (c i) + 1 := Nat.succ_le_succ (card_image_le.trans h2)
      _ ≤ sm := hsm _
  readers_card k := by
    have h1 : readers (reads G c) k ⊆ (univ.filter fun i => c i = k) ∪
        (univ.filter fun x : U × U => c x.1 = k ∧ x.2 ∈ G.N x.1 ∧ c x.2 ≠ k).image Prod.snd := by
      intro i hi
      obtain ⟨j, hj, hjk⟩ := mem_image.mp (mem_filter.mp hi).2
      by_cases hc : c i = k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hc⟩)
      · rcases mem_insert.mp hj with rfl | hj
        · exact absurd hjk hc
        · exact mem_union_right _ (mem_image.mpr ⟨(j, i),
            mem_filter.mpr ⟨mem_univ _, hjk, (G.symm i j).mp hj, hc⟩, rfl⟩)
    calc (readers (reads G c) k).card ≤ (univ.filter fun i => c i = k).card + crossEdges G c k :=
          (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      _ ≤ κ + sm := Nat.add_le_add (hκ k) (by have := hsm k; omega)

end Locality

/-! ### Bounds on the outcomes from Assumption 2 -/

/-- Under Assumption 2 the outcomes are bounded, uniformly in the population. -/
lemma exists_outcome_bound (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ)
    (hψ : BoundedVariationPsi fun z e => g z + f e) (E₀ : ℝ) :
    ∃ A B : ℝ, (∀ b, |α + g b| ≤ A) ∧ ∀ (U : Type u) [DecidableEq U] (G : Graph U) (ε : U → ℝ),
      (∀ i, |ε i| ≤ E₀) → ∀ i z, |outcome G α g f ε i z| ≤ B := by
  set A := |α + g true| + |α + g false| with hA
  have hAb : ∀ b, |α + g b| ≤ A := by
    intro b; cases b <;> rw [hA] <;> linarith [abs_nonneg (α + g true), abs_nonneg (α + g false)]
  set V := (eVariationOn (fun e => g true + f e) (Set.Icc 0 1)).toReal
  refine ⟨A, A + (V + |f 0|) + E₀, hAb, fun U _ G ε hε i z => ?_⟩
  have hf : |f (expo G z i)| ≤ V + |f 0| := by
    have h1 := (hψ true).dist_le (x := expo G z i) (y := 0)
      ⟨expo_nonneg G z i, expo_le_one G z i⟩ ⟨le_rfl, zero_le_one⟩
    rw [Real.dist_eq, add_sub_add_left_eq_sub] at h1
    have h2 := abs_add_le (f (expo G z i) - f 0) (f 0)
    rw [sub_add_cancel] at h2
    linarith
  unfold outcome
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hAb _) hf)) (hε i))

/-! ### The bounds in the paper's form -/

section Assemble

variable {U C : Type*} [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C] [Nonempty U]

/-- The union bound over a finite set of candidate thresholds. -/
lemma select_union_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {H : Finset ℝ} (M : ℝ → ℝ)
    (Mhat : Ω → ℝ → ℝ) {hs : ℝ} (hhat : Ω → ℝ) {Δ : ℝ} (hsH : hs ∈ H) (hhH : ∀ ω, hhat ω ∈ H)
    (hΔ : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → Δ ≤ |M h - M h'|) (hopt : ∀ h ∈ H, M hs ≤ M h)
    (hmin : ∀ ω, ∀ h ∈ H, Mhat ω (hhat ω) ≤ Mhat ω h) :
    D.Pr (fun ω => hhat ω ≠ hs) ≤ ∑ h ∈ H, D.Pr (fun ω => Δ / 2 ≤ |Mhat ω h - M h|) := by
  classical
  have h := selection_error_le D (H := H) (fun h => M h) (fun ω h => Mhat ω h) ⟨hs, hsH⟩
    (fun ω => ⟨hhat ω, hhH ω⟩) Δ (fun h hne => by
      have h1 := hΔ h h.property hs hsH fun e => hne (Subtype.ext e)
      rw [abs_of_nonneg (sub_nonneg.mpr (hopt h h.property))] at h1
      linarith) fun ω h => hmin ω h h.property
  rw [← sum_coe_sort H fun h => D.Pr (fun ω => Δ / 2 ≤ |Mhat ω h - M h|)]
  refine le_of_eq_of_le ?_ h
  unfold FiniteDesign.Pr FiniteDesign.ind
  simp only [ne_eq, Subtype.mk.injEq]

/-- The two-term bound with rate `k = p(1−p)/(c d)` is at most the paper's three-term bound. -/
lemma le_selectionBound {S card Dc Δ U₀ δt n p c C d A M k : ℝ} (hcard0 : 0 ≤ card)
    (hcard : card ≤ Dc) (hk : k = p * (1 - p) / (c * d))
    (hS : S ≤ card * max (Real.exp (-(k * n * (Δ / 8 - δt)) + 1))
      (Real.exp (-(k * n * (Δ ^ 2 / (16 * U₀) ^ 2 - δt)) + 1))) :
    S ≤ selectionBound Dc Δ U₀ δt n p c C d A M := by
  refine hS.trans ?_
  unfold selectionBound
  have e1 : k * n * (Δ / 8 - δt) = (Δ / 8 - δt) * n * (p * (1 - p)) / (c * d) := by
    rw [hk]; ring
  have e2 : k * n * (Δ ^ 2 / (16 * U₀) ^ 2 - δt)
      = (Δ ^ 2 / (16 * U₀) ^ 2 - δt) * n * (p * (1 - p)) / (c * d) := by rw [hk]; ring
  rw [e1, e2]
  exact mul_le_mul (by linarith) (le_max_left _ _) (le_max_of_le_left (Real.exp_nonneg _))
    (by linarith)

end Assemble

/-- **Theorem 1 and Corollary 1, for a local design.** For `0 < p < 1`, outcome functions of
bounded variation and residuals bounded by `E₀`, there is a rate `k > 0` that works for every
population, graph and cluster map with locality constants `s`, `L`. -/
theorem exists_rate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s L : ℕ} (hs : 0 < s) (hL : 0 < L)
    (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (hψ : BoundedVariationPsi fun z e => g z + f e) (E₀ : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ (U : Type u) (C : Type v) [Fintype U] [DecidableEq U] [Nonempty U]
      [Fintype C] [DecidableEq C] (G : Graph U) (cl : U → C) (_ : IsLocal G cl s L) (ε : U → ℝ)
      (_ : ∀ i, |ε i| ≤ E₀) (H : Finset ℝ) (_ : ∀ h ∈ H, h ≤ 1) (_ : H.Nontrivial) (Δ U₀ : ℝ)
      (_ : 0 < Δ) (_ : 0 < U₀)
      (_ : ∀ h ∈ H, |biasStar (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h| ≤ U₀),
      ((∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
          Δ ≤ |mseStar (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h
            - mseStar (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h'|) →
        ∑ h ∈ H, (bernUniform C p hp0.le hp1.le).Pr (fun ω => Δ / 2 ≤
            |mseHat (bernUniform C p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω
              - mseStar (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h|)
          ≤ H.card * max (Real.exp (-(k * Fintype.card U * (Δ / 8 - 0)) + 1))
            (Real.exp (-(k * Fintype.card U * (Δ ^ 2 / (16 * U₀) ^ 2 - 0)) + 1))) ∧
      ∀ Us δ : ℝ, (∀ h ∈ H,
          |biasTrue (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h| ≤ Us) →
        (∀ e ∈ Set.Icc (0 : ℝ) 1, |f e - slopeStar (bernUniform C p hp0.le hp1.le) (coinAssign cl)
          G (outcome G α g f ε) * e| ≤ δ) →
        (∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
          Δ ≤ |mseTrue (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h
            - mseTrue (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h'|) →
        ∑ h ∈ H, (bernUniform C p hp0.le hp1.le).Pr (fun ω => Δ / 2 ≤
            |mseHat (bernUniform C p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω
              - mseTrue (bernUniform C p hp0.le hp1.le) (coinAssign cl) G α g f ε h|)
          ≤ H.card * max
            (Real.exp (-(k * Fintype.card U * (Δ / 8 - (16 * δ ^ 2 + 8 * δ * Us))) + 1))
            (Real.exp (-(k * Fintype.card U
              * (Δ ^ 2 / (16 * U₀) ^ 2 - (16 * δ ^ 2 + 8 * δ * Us))) + 1)) := by
  obtain ⟨A, B, hA, hB⟩ := exists_outcome_bound.{u} α g f hψ E₀
  set q := min p (1 - p) with hq
  have hq0 : 0 < q := lt_min hp0 (by linarith)
  refine ⟨rate A (max B 0) q s L, rate_pos (le_max_right _ _) hq0 hs hL, ?_⟩
  intro U C _ _ _ _ _ G cl hG ε hε H hH hH2 Δ U₀ hΔ hU hbU
  have hB' : ∀ i z, |outcome G α g f ε i z| ≤ max B 0 := fun i z =>
    (hB U G ε hε i z).trans (le_max_left _ _)
  refine ⟨fun hgap => ?_, fun Us δ hbUs hδ hgap => ?_⟩
  · simp only [sub_zero]
    exact sum_Pr_mseStar_le hG hq0 (min_le_left _ _) (min_le_right _ _) hs hL α g f ε hA hB' hH
      hH2 hΔ hU hgap hbU
  · exact sum_Pr_mseTrue_le hG hq0 (min_le_left _ _) (min_le_right _ _) hs hL α g f ε hA hB' hH
      hH2 hΔ hU hgap hbU hbUs hδ

/-- **Theorem 1, unit-level Bernoulli randomization.** Fix `0 < p < 1` (Assumption 1), an outcome
function `ψ(z, e) = g(z) + f(e)` of bounded variation (Assumption 2), a degree bound `d_max`
(Assumption 3) and a bound `E₀` on the residuals. There is a constant `c > 0` such that for every
population and graph with degrees between `1` and `d_max`, all residuals bounded by `E₀`, every
finite set `H` of at least two thresholds `h ≤ 1`, every `Δ > 0` that is at most the gaps
`|M*(h) − M*(h')|` and every `U > 0` with `|b*(τ̂_h)| ≤ U`: if `h*` minimizes `M*` and `ĥ`
minimizes `M̂` over `H`, then
`P{ĥ ≠ h*} ≤ ∑_h P{|M̂(h) − M*(h)| ≥ Δ/2} ≤ 3D max{…}`, for every `D ≥ |H|` and any values of the
parameters `C`, `A_{n,2}`, `M_{n,2}` of the third term. -/
theorem theorem1_unit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {dmax : ℕ} (hd : 0 < dmax) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (hψ : BoundedVariationPsi fun z e => g z + f e) (E₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Type u) [Fintype U] [DecidableEq U] [Nonempty U] (G : Graph U)
      (_ : ∀ i, 0 < G.deg i) (_ : ∀ i, G.deg i ≤ dmax) (ε : U → ℝ) (_ : ∀ i, |ε i| ≤ E₀)
      (H : Finset ℝ) (_ : ∀ h ∈ H, h ≤ 1) (_ : H.Nontrivial) (Δ U₀ : ℝ) (_ : 0 < Δ) (_ : 0 < U₀)
      (_ : ∀ h ∈ H, |biasStar (bernUniform U p hp0.le hp1.le) id G α g f ε h| ≤ U₀)
      (_ : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
        Δ ≤ |mseStar (bernUniform U p hp0.le hp1.le) id G α g f ε h
          - mseStar (bernUniform U p hp0.le hp1.le) id G α g f ε h'|)
      (hs : ℝ) (hhat : (U → Bool) → ℝ) (_ : hs ∈ H) (_ : ∀ z, hhat z ∈ H)
      (_ : ∀ h ∈ H, mseStar (bernUniform U p hp0.le hp1.le) id G α g f ε hs
        ≤ mseStar (bernUniform U p hp0.le hp1.le) id G α g f ε h)
      (_ : ∀ z, ∀ h ∈ H,
        mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) (hhat z) z
          ≤ mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) h z)
      (Dc C A M : ℝ) (_ : (H.card : ℝ) ≤ Dc),
      (bernUniform U p hp0.le hp1.le).Pr (fun z => hhat z ≠ hs)
          ≤ ∑ h ∈ H, (bernUniform U p hp0.le hp1.le).Pr (fun z => Δ / 2 ≤
            |mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) h z
              - mseStar (bernUniform U p hp0.le hp1.le) id G α g f ε h|) ∧
      ∑ h ∈ H, (bernUniform U p hp0.le hp1.le).Pr (fun z => Δ / 2 ≤
            |mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) h z
              - mseStar (bernUniform U p hp0.le hp1.le) id G α g f ε h|)
          ≤ selectionBound Dc Δ U₀ 0 (Fintype.card U) p c C dmax A M := by
  obtain ⟨k, hk, hmain⟩ := exists_rate.{u, u} hp0 hp1 (s := dmax + 1) (L := dmax + 1)
    (Nat.succ_pos _) (Nat.succ_pos _) α g f hψ E₀
  have hd' : (0 : ℝ) < dmax := by exact_mod_cast hd
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  refine ⟨p * (1 - p) / (k * dmax), by positivity, ?_⟩
  intro U _ _ _ G hdeg hdm ε hε H hH hH2 Δ U₀ hΔ hU hbU hgap hs hhat hsH hhH hopt hmin Dc C A M hDc
  refine ⟨select_union_le _ _ _ hhat hsH hhH hgap hopt hmin, ?_⟩
  exact le_selectionBound (Nat.cast_nonneg _) hDc (by field_simp)
    ((hmain U U G id (isLocal_unit G hdeg hdm) ε hε H hH hH2 Δ U₀ hΔ hU hbU).1 hgap)

/-- **Corollary 1, unit-level Bernoulli randomization.** In the setting of `theorem1_unit`, let
`|f(e) − γ*e| ≤ δ` on `[0, 1]`, `|b**(τ̂_h)| ≤ U*` and `δ̃ = 16δ² + 8δU*`, with `Δ > 0` at most
the gaps of the true mean squared error `M**`. If `h**` minimizes `M**` and `ĥ` minimizes `M̂` over
`H`, then `P{ĥ ≠ h**} ≤ ∑_h P{|M̂(h) − M**(h)| ≥ Δ/2} ≤ 3D max{…}`, with `δ̃` subtracted in each
exponent as printed. -/
theorem corollary1_unit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {dmax : ℕ} (hd : 0 < dmax) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (hψ : BoundedVariationPsi fun z e => g z + f e) (E₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Type u) [Fintype U] [DecidableEq U] [Nonempty U] (G : Graph U)
      (_ : ∀ i, 0 < G.deg i) (_ : ∀ i, G.deg i ≤ dmax) (ε : U → ℝ) (_ : ∀ i, |ε i| ≤ E₀)
      (H : Finset ℝ) (_ : ∀ h ∈ H, h ≤ 1) (_ : H.Nontrivial) (Δ U₀ Us δ : ℝ) (_ : 0 < Δ)
      (_ : 0 < U₀)
      (_ : ∀ h ∈ H, |biasStar (bernUniform U p hp0.le hp1.le) id G α g f ε h| ≤ U₀)
      (_ : ∀ h ∈ H, |biasTrue (bernUniform U p hp0.le hp1.le) id G α g f ε h| ≤ Us)
      (_ : ∀ e ∈ Set.Icc (0 : ℝ) 1, |f e - slopeStar (bernUniform U p hp0.le hp1.le) id G
        (outcome G α g f ε) * e| ≤ δ)
      (_ : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
        Δ ≤ |mseTrue (bernUniform U p hp0.le hp1.le) id G α g f ε h
          - mseTrue (bernUniform U p hp0.le hp1.le) id G α g f ε h'|)
      (hs : ℝ) (hhat : (U → Bool) → ℝ) (_ : hs ∈ H) (_ : ∀ z, hhat z ∈ H)
      (_ : ∀ h ∈ H, mseTrue (bernUniform U p hp0.le hp1.le) id G α g f ε hs
        ≤ mseTrue (bernUniform U p hp0.le hp1.le) id G α g f ε h)
      (_ : ∀ z, ∀ h ∈ H,
        mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) (hhat z) z
          ≤ mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) h z)
      (Dc C A M : ℝ) (_ : (H.card : ℝ) ≤ Dc),
      (bernUniform U p hp0.le hp1.le).Pr (fun z => hhat z ≠ hs)
          ≤ ∑ h ∈ H, (bernUniform U p hp0.le hp1.le).Pr (fun z => Δ / 2 ≤
            |mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) h z
              - mseTrue (bernUniform U p hp0.le hp1.le) id G α g f ε h|) ∧
      ∑ h ∈ H, (bernUniform U p hp0.le hp1.le).Pr (fun z => Δ / 2 ≤
            |mseHat (bernUniform U p hp0.le hp1.le) id G (outcome G α g f ε) h z
              - mseTrue (bernUniform U p hp0.le hp1.le) id G α g f ε h|)
          ≤ selectionBound Dc Δ U₀ (16 * δ ^ 2 + 8 * δ * Us) (Fintype.card U) p c C dmax A M := by
  obtain ⟨k, hk, hmain⟩ := exists_rate.{u, u} hp0 hp1 (s := dmax + 1) (L := dmax + 1)
    (Nat.succ_pos _) (Nat.succ_pos _) α g f hψ E₀
  have hd' : (0 : ℝ) < dmax := by exact_mod_cast hd
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  refine ⟨p * (1 - p) / (k * dmax), by positivity, ?_⟩
  intro U _ _ _ G hdeg hdm ε hε H hH hH2 Δ U₀ Us δ hΔ hU hbU hbUs hδ hgap hs hhat hsH hhH hopt
    hmin Dc C A M hDc
  refine ⟨select_union_le _ _ _ hhat hsH hhH hgap hopt hmin, ?_⟩
  exact le_selectionBound (Nat.cast_nonneg _) hDc (by field_simp)
    ((hmain U U G id (isLocal_unit G hdeg hdm) ε hε H hH hH2 Δ U₀ hΔ hU hbU).2 Us δ hbUs hδ hgap)

/-- **Theorem 1, cluster-level Bernoulli randomization.** As `theorem1_unit`, with each cluster
treated independently with probability `p` and `s_max` in place of `d_max`: the number of edges from
any cluster to the others, plus one, is at most `s_max`. The clusters have at most `κ` units; the
paper does not state this bound, and the constant `c` depends on it. -/
theorem theorem1_cluster {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {smax κ : ℕ} (hsm : 0 < smax) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (hψ : BoundedVariationPsi fun z e => g z + f e) (E₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Type u) (K : Type v) [Fintype U] [DecidableEq U] [Nonempty U]
      [Fintype K] [DecidableEq K] (G : Graph U) (cl : U → K) (_ : ∀ i, 0 < G.deg i)
      (_ : ∀ k, (univ.filter fun i => cl i = k).card ≤ κ) (_ : ∀ k, crossEdges G cl k + 1 ≤ smax)
      (ε : U → ℝ) (_ : ∀ i, |ε i| ≤ E₀)
      (H : Finset ℝ) (_ : ∀ h ∈ H, h ≤ 1) (_ : H.Nontrivial) (Δ U₀ : ℝ) (_ : 0 < Δ) (_ : 0 < U₀)
      (_ : ∀ h ∈ H, |biasStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h| ≤ U₀)
      (_ : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
        Δ ≤ |mseStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h
          - mseStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h'|)
      (hs : ℝ) (hhat : (K → Bool) → ℝ) (_ : hs ∈ H) (_ : ∀ ω, hhat ω ∈ H)
      (_ : ∀ h ∈ H, mseStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε hs
        ≤ mseStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h)
      (_ : ∀ ω, ∀ h ∈ H,
        mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) (hhat ω) ω
          ≤ mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω)
      (Dc C A M : ℝ) (_ : (H.card : ℝ) ≤ Dc),
      (bernUniform K p hp0.le hp1.le).Pr (fun ω => hhat ω ≠ hs)
          ≤ ∑ h ∈ H, (bernUniform K p hp0.le hp1.le).Pr (fun ω => Δ / 2 ≤
            |mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω
              - mseStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h|) ∧
      ∑ h ∈ H, (bernUniform K p hp0.le hp1.le).Pr (fun ω => Δ / 2 ≤
            |mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω
              - mseStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h|)
          ≤ selectionBound Dc Δ U₀ 0 (Fintype.card U) p c C smax A M := by
  obtain ⟨k, hk, hmain⟩ := exists_rate.{u, v} hp0 hp1 (s := smax) (L := κ + smax)
    hsm (by omega) α g f hψ E₀
  have hd' : (0 : ℝ) < smax := by exact_mod_cast hsm
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  refine ⟨p * (1 - p) / (k * smax), by positivity, ?_⟩
  intro U K _ _ _ _ _ G cl hdeg hκ hcr ε hε H hH hH2 Δ U₀ hΔ hU hbU hgap hs hhat hsH hhH hopt hmin
    Dc C A M hDc
  refine ⟨select_union_le _ _ _ hhat hsH hhH hgap hopt hmin, ?_⟩
  exact le_selectionBound (Nat.cast_nonneg _) hDc (by field_simp)
    ((hmain U K G cl (isLocal_cluster G cl hdeg hκ hcr) ε hε H hH hH2 Δ U₀ hΔ hU hbU).1 hgap)

/-- **Corollary 1, cluster-level Bernoulli randomization.** As `corollary1_unit`, with `s_max` in
place of `d_max` and clusters of at most `κ` units (see `theorem1_cluster`). -/
theorem corollary1_cluster {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {smax κ : ℕ} (hsm : 0 < smax)
    (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (hψ : BoundedVariationPsi fun z e => g z + f e) (E₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Type u) (K : Type v) [Fintype U] [DecidableEq U] [Nonempty U]
      [Fintype K] [DecidableEq K] (G : Graph U) (cl : U → K) (_ : ∀ i, 0 < G.deg i)
      (_ : ∀ k, (univ.filter fun i => cl i = k).card ≤ κ) (_ : ∀ k, crossEdges G cl k + 1 ≤ smax)
      (ε : U → ℝ) (_ : ∀ i, |ε i| ≤ E₀)
      (H : Finset ℝ) (_ : ∀ h ∈ H, h ≤ 1) (_ : H.Nontrivial) (Δ U₀ Us δ : ℝ) (_ : 0 < Δ)
      (_ : 0 < U₀)
      (_ : ∀ h ∈ H, |biasStar (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h| ≤ U₀)
      (_ : ∀ h ∈ H, |biasTrue (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h| ≤ Us)
      (_ : ∀ e ∈ Set.Icc (0 : ℝ) 1, |f e - slopeStar (bernUniform K p hp0.le hp1.le)
        (coinAssign cl) G (outcome G α g f ε) * e| ≤ δ)
      (_ : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
        Δ ≤ |mseTrue (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h
          - mseTrue (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h'|)
      (hs : ℝ) (hhat : (K → Bool) → ℝ) (_ : hs ∈ H) (_ : ∀ ω, hhat ω ∈ H)
      (_ : ∀ h ∈ H, mseTrue (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε hs
        ≤ mseTrue (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h)
      (_ : ∀ ω, ∀ h ∈ H,
        mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) (hhat ω) ω
          ≤ mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω)
      (Dc C A M : ℝ) (_ : (H.card : ℝ) ≤ Dc),
      (bernUniform K p hp0.le hp1.le).Pr (fun ω => hhat ω ≠ hs)
          ≤ ∑ h ∈ H, (bernUniform K p hp0.le hp1.le).Pr (fun ω => Δ / 2 ≤
            |mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω
              - mseTrue (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h|) ∧
      ∑ h ∈ H, (bernUniform K p hp0.le hp1.le).Pr (fun ω => Δ / 2 ≤
            |mseHat (bernUniform K p hp0.le hp1.le) (coinAssign cl) G (outcome G α g f ε) h ω
              - mseTrue (bernUniform K p hp0.le hp1.le) (coinAssign cl) G α g f ε h|)
          ≤ selectionBound Dc Δ U₀ (16 * δ ^ 2 + 8 * δ * Us) (Fintype.card U) p c C smax A M := by
  obtain ⟨k, hk, hmain⟩ := exists_rate.{u, v} hp0 hp1 (s := smax) (L := κ + smax)
    hsm (by omega) α g f hψ E₀
  have hd' : (0 : ℝ) < smax := by exact_mod_cast hsm
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  refine ⟨p * (1 - p) / (k * smax), by positivity, ?_⟩
  intro U K _ _ _ _ _ G cl hdeg hκ hcr ε hε H hH hH2 Δ U₀ Us δ hΔ hU hbU hbUs hδ hgap hs hhat hsH
    hhH hopt hmin Dc C A M hDc
  refine ⟨select_union_le _ _ _ hhat hsH hhH hgap hopt hmin, ?_⟩
  exact le_selectionBound (Nat.cast_nonneg _) hDc (by field_simp)
    ((hmain U K G cl (isLocal_cluster G cl hdeg hκ hcr) ε hε H hH hH2 Δ U₀ hΔ hU hbU).2 Us δ hbUs
      hδ hgap)

end TMB

end Papers.arxiv_2405_15887
