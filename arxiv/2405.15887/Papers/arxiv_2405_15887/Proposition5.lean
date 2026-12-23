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

public import Papers.arxiv_2405_15887.Setting

/-!
# Proposition 5 for a finite set of thresholds

Proposition 5 takes the expected supremum of a normalized difference over thresholds `ĥ` with
`δ/2 < |h* − ĥ| < δ`, as `δ → 0`. The paper selects thresholds from a finite set `H` (§4). For such
a set the range of the supremum is empty as soon as `δ` is at most the smallest distance between two
thresholds, so the limit is zero for a trivial reason: the statement holds for every pair of
criteria and says nothing about their rate of convergence.

## Main results

* `prop5_range_empty`: the range of the supremum is empty for small `δ`.
* `prop5_finite`: the limit in Proposition 5, with the supremum over an empty set read as `0`.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators Topology
open Filter Finset Causalean.Experimentation.DesignBased

namespace TMB

/-- For a finite set of thresholds there is `δ₀ > 0` such that no two of them are at a distance in
`(δ/2, δ)` when `δ ≤ δ₀`. -/
theorem prop5_range_empty (H : Finset ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ hs ∈ H, ∀ h ∈ H,
      ¬ (δ / 2 < |hs - h| ∧ |hs - h| < δ) := by
  classical
  have key : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ H.offDiag, δ₀ ≤ |x.1 - x.2| := by
    rcases H.offDiag.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · refine ⟨H.offDiag.inf' hne fun x => |x.1 - x.2|, ?_, fun x hx => inf'_le _ hx⟩
      rw [lt_inf'_iff]
      exact fun x hx => abs_pos.mpr (sub_ne_zero.mpr (mem_offDiag.mp hx).2.2)
  obtain ⟨δ₀, h0, h1⟩ := key
  refine ⟨δ₀, h0, fun δ hδ hδ' hs hsH h hH hr => ?_⟩
  rcases eq_or_ne hs h with rfl | hne
  · rw [sub_self, abs_zero] at hr; linarith
  · have := h1 (hs, h) (mem_offDiag.mpr ⟨hsH, hH, hne⟩)
    simp only at this
    linarith [hr.2]

/-- **Proposition 5 for a finite set `H` of thresholds.** For every population `n`, every `h* ∈ H`
and any criteria `M̂ᵇ` and `Mᵇ`,
`E[sup_{δ/2 < |h* − h| < δ} √n (M̂ᵇ(h) − Mᵇ(h) − M̂ᵇ(h*) − Mᵇ(h*))] → 0` as `δ → 0`, with the
supremum over `h ∈ H`. The supremum is over the empty set for small `δ`, and is read as `0`. -/
theorem prop5_finite {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (H : Finset ℝ) {hs : ℝ}
    (hsH : hs ∈ H) (n : ℕ) (Mhat : Ω → ℝ → ℝ) (M : ℝ → ℝ) :
    Tendsto (fun δ : ℝ => D.E fun ω =>
        ⨆ h : {h : ℝ // h ∈ H ∧ δ / 2 < |hs - h| ∧ |hs - h| < δ},
          Real.sqrt n * (Mhat ω h - M h - Mhat ω hs - M hs))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ₀, h0, h1⟩ := prop5_range_empty H
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT h0] with δ hδ
  have : IsEmpty {h : ℝ // h ∈ H ∧ δ / 2 < |hs - h| ∧ |hs - h| < δ} :=
    ⟨fun h => h1 δ hδ.1 hδ.2 hs hsH h h.property.1 h.property.2⟩
  simp only [Real.iSup_of_isEmpty, FiniteDesign.E, mul_zero, sum_const_zero]

end TMB

end Papers.arxiv_2405_15887
