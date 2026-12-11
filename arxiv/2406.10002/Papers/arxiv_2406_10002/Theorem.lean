/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Monico, "An elementary proof of a
   universal approximation theorem", arXiv:2406.10002 (v2), https://arxiv.org/abs/2406.10002.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2406_10002.Definitions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2406_10002.Separation

/-!
# Theorem 3.4: A Universal Approximation Theorem

Formalizes Theorem 3.4 of Chris Monico's *An elementary proof of a universal
approximation theorem* (`arXiv:2406.10002v2`):
for any 0-1 squashing function `σ`, compact set `K ⊆ ℝ^n`, and continuous function `T : K → ℝ`,
`𝒩_4` is dense in `C(K, ℝ)` with respect to the uniform (`sup`) norm.
-/

namespace Papers.arxiv_2406_10002

public section

/-- Closedness of `{x ∈ K | a ≤ φ x ∧ φ x ≤ b}` when `K` is compact and `φ` is continuous on `K`. -/
private lemma isClosed_sep_Icc {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContinuousOn φ K) (a b : ℝ) :
    IsClosed {x ∈ K | a ≤ φ x ∧ φ x ≤ b} := by
  have hsub : {x ∈ K | a ≤ φ x ∧ φ x ≤ b} =
      Subtype.val '' (K.domRestrict φ ⁻¹' Set.Icc a b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Set.mem_Icc,
      Subtype.exists, Set.domRestrict_apply]
    exact ⟨fun ⟨hxK, h1, h2⟩ => ⟨x, hxK, ⟨h1, h2⟩, rfl⟩,
      fun ⟨_, hxK, ⟨h1, h2⟩, hx⟩ => hx ▸ ⟨hxK, h1, h2⟩⟩
  have hcomp_K : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcl_sub : IsClosed ((K.domRestrict φ) ⁻¹' Set.Icc a b) :=
    isClosed_Icc.preimage (continuousOn_iff_continuous_domRestrict.mp hφ)
  rw [hsub]
  exact (hcl_sub.isCompact.image continuous_subtype_val).isClosed

private noncomputable def supErr {n : ℕ} (K : Set (Fin n → ℝ)) (T f : (Fin n → ℝ) → ℝ) : ℝ :=
  sSup ((fun x => |f x - T x|) '' K)

private lemma supErr_attained {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    {T : (Fin n → ℝ) → ℝ} (hT : ContinuousOn T K) {f : (Fin n → ℝ) → ℝ} (hf : f ∈ NN σ n 4) :
    ∃ x₀ ∈ K, |f x₀ - T x₀| = supErr K T f ∧ ∀ x ∈ K, |f x - T x| ≤ |f x₀ - T x₀| := by
  have hcont : ContinuousOn (fun x => |f x - T x|) K :=
    ((NN_continuous hσ.continuous hf).continuousOn.sub hT).abs
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hKne hcont
  have hbdd : BddAbove ((fun x => |f x - T x|) '' K) :=
    ⟨|f x₀ - T x₀|, by rintro _ ⟨x, hx, rfl⟩; exact hx₀max hx⟩
  have hne_img : ((fun x => |f x - T x|) '' K).Nonempty := hKne.image _
  have hsup_eq : supErr K T f = |f x₀ - T x₀| :=
    le_antisymm (csSup_le hne_img (by rintro _ ⟨x, hx, rfl⟩; exact hx₀max hx))
      (le_csSup hbdd ⟨x₀, hx₀K, rfl⟩)
  exact ⟨x₀, hx₀K, hsup_eq.symm, fun x hx => hx₀max hx⟩

private lemma le_supErr {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    {T : (Fin n → ℝ) → ℝ} (hT : ContinuousOn T K) {f : (Fin n → ℝ) → ℝ} (hf : f ∈ NN σ n 4)
    {x : Fin n → ℝ} (hx : x ∈ K) : |f x - T x| ≤ supErr K T f := by
  obtain ⟨_, _, hx₀eq, hmax⟩ := supErr_attained hσ hK hKne hT hf
  exact hx₀eq ▸ hmax x hx

/-- Error-reduction step: if `0 < α` and `|f₀ x - T x| < 4 α / 3` on `K`, there exists
`f ∈ 𝒩_4` with `|f x - T x| < α` everywhere on `K`. -/
private lemma exists_strict_error_reduction {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {T : (Fin n → ℝ) → ℝ} (hT : ContinuousOn T K)
    {α : ℝ} (hα_pos : 0 < α) {f0 : (Fin n → ℝ) → ℝ} (hf0_mem : f0 ∈ NN σ n 4)
    (hf0_bound : ∀ x ∈ K, |f0 x - T x| < 4 * α / 3) :
    ∃ f ∈ NN σ n 4, ∀ x ∈ K, |f x - T x| < α := by
  let Uplus : Set (Fin n → ℝ) := {x ∈ K | α / 3 ≤ f0 x - T x ∧ f0 x - T x ≤ 4 * α / 3}
  let Uminus : Set (Fin n → ℝ) := {x ∈ K | -(4 * α / 3) ≤ f0 x - T x ∧ f0 x - T x ≤ -(α / 3)}
  have hdiff_cont : ContinuousOn (fun x => f0 x - T x) K :=
    (NN_continuous hσ.continuous hf0_mem).continuousOn.sub hT
  have hUplus_closed : IsClosed Uplus := isClosed_sep_Icc hK hdiff_cont (α / 3) (4 * α / 3)
  have hUminus_closed : IsClosed Uminus :=
    isClosed_sep_Icc hK hdiff_cont (-(4 * α / 3)) (-(α / 3))
  have hdisj : Disjoint Uplus Uminus := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hP₁, _⟩ ⟨_, _, hM₂⟩
    linarith
  have hUplus_sub : Uplus ⊆ K := fun _ ⟨hxK, _⟩ => hxK
  have hUminus_sub : Uminus ⊆ K := fun _ ⟨hxK, _⟩ => hxK
  obtain ⟨H, hH_mem, hH_01, hH_minus, hH_plus⟩ :=
    lemma_setset_ii hσ hK hUplus_sub hUminus_sub
      hUplus_closed hUminus_closed hdisj (ε := 1 / 6) (by norm_num)
  let f : (Fin n → ℝ) → ℝ := fun x => α / 2 + 1 * f0 x + (-α) * H x
  have hf_mem : f ∈ NN σ n 4 :=
    NN_affine_comb (k := 4) (by decide) hf0_mem
      (NNSigmaLayer_subset_NN_succ (k := 3) (by decide) hH_mem) (α / 2) 1 (-α)
  refine ⟨f, hf_mem, fun x hxK => ?_⟩
  have hfx : f x - T x = (f0 x - T x) - α * H x + α / 2 := by dsimp only [f]; ring
  rw [hfx, abs_lt]
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp (hf0_bound x hxK)
  obtain ⟨hH0, hH1⟩ := hH_01 x
  by_cases hxP : α / 3 ≤ f0 x - T x
  · have hHp : 5 / 6 < H x := by linarith [hH_plus x ⟨hxK, hxP, le_of_lt hhigh⟩]
    constructor <;> nlinarith
  · by_cases hxM : f0 x - T x ≤ -(α / 3)
    · have hHm : H x < 1 / 6 := hH_minus x ⟨hxK, le_of_lt hlow, hxM⟩
      constructor <;> nlinarith
    · push Not at hxP hxM
      constructor <;> nlinarith

/-- **Theorem 3.4 (uniform pointwise form)** (`arXiv:2406.10002v2`):
For any 0-1 squashing function `σ`, compact `K ⊆ ℝ^n`, continuous `T : K → ℝ`, and `ε > 0`,
there exists `f ∈ 𝒩_4` such that `|f x - T x| < ε` for all `x ∈ K`. -/
theorem universal_approximation_uniform {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {T : (Fin n → ℝ) → ℝ} (hT : ContinuousOn T K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ NN σ n 4, ∀ x ∈ K, |f x - T x| < ε := by
  by_cases hKempty : K = ∅
  · subst hKempty
    exact ⟨fun _ => 0, NN_const (by decide) 0, fun _ hx => False.elim hx⟩
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
  let errs : Set ℝ := supErr K T '' NN σ n 4
  have herrs_ne : errs.Nonempty :=
    ⟨supErr K T (fun _ => 0), fun _ => 0, NN_const (by decide : 1 ≤ 4) 0, rfl⟩
  have herrs_nonneg : ∀ s ∈ errs, 0 ≤ s := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨x₀, _, hx₀eq, _⟩ := supErr_attained hσ hK hKne hT hf
    rw [← hx₀eq]
    exact abs_nonneg _
  have herrs_bdd : BddBelow errs := ⟨0, herrs_nonneg⟩
  let α := sInf errs
  have hα_nonneg : 0 ≤ α := le_csInf herrs_ne herrs_nonneg
  have hα_zero : α = 0 := by
    by_contra hα_ne
    have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα_ne)
    obtain ⟨s, ⟨f0, hf0_mem, rfl⟩, hs_lt⟩ :=
      exists_lt_of_csInf_lt herrs_ne (show α < 4 * α / 3 by linarith)
    have hf0_bound : ∀ x ∈ K, |f0 x - T x| < 4 * α / 3 :=
      fun x hx => lt_of_le_of_lt (le_supErr hσ hK hKne hT hf0_mem hx) hs_lt
    obtain ⟨f, hf_mem, hf_lt⟩ :=
      exists_strict_error_reduction hσ hK hT hα_pos hf0_mem hf0_bound
    obtain ⟨x₀, hx₀K, hx₀eq, _⟩ := supErr_attained hσ hK hKne hT hf_mem
    have hsup_lt : supErr K T f < α := hx₀eq ▸ hf_lt x₀ hx₀K
    have hle_sup : α ≤ supErr K T f := csInf_le herrs_bdd ⟨f, hf_mem, rfl⟩
    linarith
  have hlt_ε : α < ε := by linarith
  obtain ⟨s, ⟨f, hf_mem, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt herrs_ne hlt_ε
  exact ⟨f, hf_mem, fun x hx => lt_of_le_of_lt (le_supErr hσ hK hKne hT hf_mem hx) hs_lt⟩

/-- **Theorem 3.4 (sup-norm form in `C(K, ℝ)`)** (`arXiv:2406.10002v2`):
For every `T ∈ C(K, ℝ)` and `ε > 0`, there exists `f ∈ 𝒩_4` (restricted to `K`) with
`‖f - T‖ < ε`. -/
theorem universal_approximation_CK {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K : Set (Fin n → ℝ)} [CompactSpace K] (T : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F ∈ nnSetInCK σ K 4, ‖F - T‖ < ε := by
  classical
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let Text : (Fin n → ℝ) → ℝ := fun x => if h : x ∈ K then T ⟨x, h⟩ else 0
  have hText_cont : ContinuousOn Text K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict Text = T := by
      funext ⟨x, hx⟩
      simp [Text, hx]
    rw [heq]
    exact T.continuous
  obtain ⟨f, hf_mem, hf_approx⟩ := universal_approximation_uniform hσ hK hText_cont hε
  let F : C(K, ℝ) :=
    ⟨fun x => f x.val, (NN_continuous hσ.continuous hf_mem).comp continuous_subtype_val⟩
  have hF_mem : F ∈ nnSetInCK σ K 4 := ⟨f, hf_mem, fun _ => rfl⟩
  refine ⟨F, hF_mem, ?_⟩
  rw [ContinuousMap.norm_lt_iff _ hε]
  intro x
  have hfx := hf_approx x.val x.property
  simpa [F, Text, x.property] using hfx

/-- **Theorem 3.4 (density in `C(K, ℝ)`)** (`arXiv:2406.10002v2`):
`𝒩_4` is dense in `C(K, ℝ)` with respect to the uniform (`sup`) norm. -/
theorem dense_nn4_CK {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K : Set (Fin n → ℝ)} [CompactSpace K] :
    Dense (nnSetInCK σ K 4) := by
  rw [Metric.dense_iff]
  intro T ε hε
  obtain ⟨F, hF_mem, hF_lt⟩ := universal_approximation_CK hσ T hε
  refine ⟨F, ?_, hF_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hF_lt

end

end Papers.arxiv_2406_10002
