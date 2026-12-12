/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

/-!
# Class `𝒦` and `𝒦ℒ` comparison functions

Comparison functions as used in `arXiv:2411.11610v2` (footnotes to Definitions 4 and 6), together
with two envelope constructions which replace the piecewise affine constructions in the proofs of
Lemmas 1 and 2.

## Main declarations

* `IsClassK`, `IsClassKL`: comparison functions.
* `exists_isClassK_extension`: a class `𝒦` function on `[0, c]` extends to `[0, ∞)`.
* `exists_isClassK_le`: class `𝒦` minorants.
* `exists_le_isClassK`: class `𝒦` majorants.
* `exists_iss_bound`: the scalar estimate behind input-to-state stability.
-/

@[expose] public section

open Set Filter Topology

namespace Papers.arxiv_2411_11610

/-- A function `α` is of class `𝒦` if it is continuous and strictly increasing on `[0, ∞)` with
`α(0) = 0`.  Values at negative arguments are irrelevant. -/
structure IsClassK (α : ℝ → ℝ) : Prop where
  /-- `α` is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn α (Ici 0)
  /-- `α` is strictly increasing on `[0, ∞)`. -/
  strictMonoOn : StrictMonoOn α (Ici 0)
  /-- `α(0) = 0`. -/
  map_zero : α 0 = 0

/-- A function `β` is of class `𝒦ℒ` if `β(·, t)` is of class `𝒦` for every `t ∈ ℕ`, and `β(s, ·)` is
non-increasing with limit `0` for every `s ≥ 0`.  As `t` is discrete, this includes joint
continuity. -/
structure IsClassKL (β : ℝ → ℕ → ℝ) : Prop where
  /-- `β(·, t)` is of class `𝒦`. -/
  isClassK : ∀ t, IsClassK fun s ↦ β s t
  /-- `β(s, ·)` is non-increasing. -/
  antitone : ∀ s, 0 ≤ s → Antitone (β s)
  /-- `β(s, t) → 0` for `t → ∞`. -/
  tendsto : ∀ s, 0 ≤ s → Tendsto (β s) atTop (𝓝 0)

namespace IsClassK
variable {α β : ℝ → ℝ}

lemma mono (h : IsClassK α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : α a ≤ α b :=
  h.strictMonoOn.monotoneOn ha (ha.trans hab) hab

lemma nonneg (h : IsClassK α) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ α a :=
  h.map_zero ▸ h.mono le_rfl ha

lemma pos (h : IsClassK α) {a : ℝ} (ha : 0 < a) : 0 < α a :=
  h.map_zero ▸ h.strictMonoOn self_mem_Ici ha.le ha

lemma id : IsClassK fun s ↦ s := ⟨continuousOn_id, strictMonoOn_id, rfl⟩

lemma comp (hα : IsClassK α) (hβ : IsClassK β) : IsClassK fun s ↦ α (β s) where
  continuousOn := hα.continuousOn.comp hβ.continuousOn fun _ h ↦ hβ.nonneg h
  strictMonoOn _ ha _ hb hab := hα.strictMonoOn (hβ.nonneg ha) (hβ.nonneg hb)
    (hβ.strictMonoOn ha hb hab)
  map_zero := by rw [hβ.map_zero, hα.map_zero]

lemma const_mul (hα : IsClassK α) {c : ℝ} (hc : 0 < c) : IsClassK fun s ↦ c * α s where
  continuousOn := continuousOn_const.mul hα.continuousOn
  strictMonoOn _ ha _ hb hab := mul_lt_mul_of_pos_left (hα.strictMonoOn ha hb hab) hc
  map_zero := by rw [hα.map_zero, mul_zero]

/-- A class `𝒦` function is small near `0`. -/
lemma exists_le (h : IsClassK α) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ a, 0 ≤ a → a ≤ δ → α a < ε := by
  have h1 : ∀ᶠ a in 𝓝[≥] (0 : ℝ), α a < ε :=
    (h.continuousOn 0 self_mem_Ici).eventually_lt_const (by rwa [h.map_zero])
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp h1
  exact ⟨δ, hδ, fun a h0 h1 ↦ hsub ⟨h0, h1⟩⟩

/-- `α(a + b) ≤ α(2a) + α(2b)`. -/
lemma add_le (h : IsClassK α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α (a + b) ≤ α (2 * a) + α (2 * b) := by
  rcases le_total a b with hab | hab
  · linarith [h.mono (add_nonneg ha hb) (show a + b ≤ 2 * b by linarith),
      h.nonneg (show 0 ≤ 2 * a by linarith)]
  · linarith [h.mono (add_nonneg ha hb) (show a + b ≤ 2 * a by linarith),
      h.nonneg (show 0 ≤ 2 * b by linarith)]

/-- An unbounded class `𝒦` function has a right inverse of class `𝒦`. -/
lemma exists_rightInverse (h : IsClassK α) (htop : Tendsto α atTop atTop) :
    ∃ ψ, IsClassK ψ ∧ ∀ s, 0 ≤ s → α (ψ s) = s := by
  have himg : α '' Ici 0 = Ici 0 := by
    refine Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact h.nonneg ha) fun s hs ↦ ?_
    obtain ⟨b, hb0, hb⟩ := ((eventually_ge_atTop (0 : ℝ)).and (htop.eventually_ge_atTop s)).exists
    obtain ⟨a, ha, hes⟩ := intermediate_value_Icc hb0 (h.continuousOn.mono Icc_subset_Ici_self)
      ⟨h.map_zero.le.trans hs, hb⟩
    exact ⟨a, ha.1, hes⟩
  let e : Ici (0 : ℝ) ≃o Ici (0 : ℝ) :=
    (h.strictMonoOn.orderIso α (Ici 0)).trans (Set.orderIsoOfEq _ _ himg)
  have he : ∀ a, ((e a : Ici (0 : ℝ)) : ℝ) = α a := fun _ ↦ rfl
  refine ⟨fun s ↦ e.symm (projIci 0 s), ⟨?_, ?_, ?_⟩, fun s hs ↦ ?_⟩
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_const.max continuous_id).subtype_mk _))).continuousOn
  · intro a ha b hb hab
    have : projIci 0 a < projIci 0 b := by
      rw [projIci_of_mem ha, projIci_of_mem hb]; exact hab
    exact e.symm.strictMono this
  · have h0 : e ⟨0, self_mem_Ici⟩ = ⟨0, self_mem_Ici⟩ := Subtype.ext (by rw [he]; exact h.map_zero)
    change ((e.symm (projIci 0 0) : Ici (0 : ℝ)) : ℝ) = 0
    rw [projIci_of_mem (self_mem_Ici (a := (0 : ℝ))), ← h0, e.symm_apply_apply]
  · change α (e.symm (projIci 0 s)) = s
    rw [← he, e.apply_symm_apply, projIci_of_mem hs]

end IsClassK

/-- The paper defines class `𝒦` functions on an interval `[0, c]`.  Every such function is the
restriction of a function which is of class `𝒦` on `[0, ∞)`. -/
theorem exists_isClassK_extension {α : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h1 : ContinuousOn α (Icc 0 c))
    (h2 : StrictMonoOn α (Icc 0 c)) (h3 : α 0 = 0) : ∃ β, IsClassK β ∧ EqOn α β (Icc 0 c) := by
  have hmem : ∀ a, 0 ≤ a → min a c ∈ Icc 0 c := fun a ha ↦ ⟨le_min ha hc, min_le_right _ _⟩
  refine ⟨fun a ↦ α (min a c) + max (a - c) 0, ⟨?_, ?_, ?_⟩, fun a ha ↦ ?_⟩
  · exact (h1.comp (by fun_prop) fun a ha ↦ hmem a ha).add (by fun_prop)
  · intro a ha b hb hab
    rcases le_or_gt c a with hca | hca
    · have hcb : c ≤ b := hca.trans hab.le
      simp only [min_eq_right hca, min_eq_right hcb, max_eq_left (sub_nonneg.mpr hca),
        max_eq_left (sub_nonneg.mpr hcb)]
      linarith
    · have h4 : min a c < min b c := by
        rw [min_eq_left hca.le]; exact lt_min hab hca
      exact add_lt_add_of_lt_of_le (h2 (hmem a ha) (hmem b hb) h4)
        (max_le_max (by linarith) le_rfl)
  · simp [h3, hc]
  · simp [ha.2]

section Envelopes
variable {ι : Type*}

/-- A Lipschitz continuous, nondecreasing minorant which is positive away from `0`. -/
lemma exists_lipschitz_minorant (a c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ i, ε ≤ a i → δ ≤ c i) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ r s, r ≤ s → g s ≤ g r + (s - r)) ∧ g 0 = 0 ∧
      (∀ r, 0 < r → 0 < g r) ∧ ∀ i, g (a i) ≤ c i := by
  let F : Option ι → ℝ → ℝ := fun o r ↦ o.elim (max r 0) fun i ↦ c i + max (r - a i) 0
  have hF0 : ∀ o r, 0 ≤ F o r := by
    rintro (_ | i) r
    · exact le_max_right _ _
    · exact add_nonneg (hc i) (le_max_right _ _)
  have hbdd : ∀ r, BddBelow (range fun o ↦ F o r) := fun r ↦
    ⟨0, by rintro _ ⟨o, rfl⟩; exact hF0 o r⟩
  have hmono : ∀ o, Monotone (F o) := by
    rintro (_ | i) r s hrs
    · exact max_le_max hrs le_rfl
    · exact add_le_add le_rfl (max_le_max (by linarith) le_rfl)
  have hlip : ∀ o r s, r ≤ s → F o s ≤ F o r + (s - r) := by
    rintro (_ | i) r s hrs
    · change max s 0 ≤ max r 0 + (s - r)
      exact max_le (by linarith [le_max_left r 0]) (by linarith [le_max_right r 0])
    · change c i + max (s - a i) 0 ≤ c i + max (r - a i) 0 + (s - r)
      have : max (s - a i) 0 ≤ max (r - a i) 0 + (s - r) :=
        max_le (by linarith [le_max_left (r - a i) 0]) (by linarith [le_max_right (r - a i) 0])
      linarith
  refine ⟨fun r ↦ ⨅ o, F o r, fun r s hrs ↦ ciInf_mono (hbdd r) fun o ↦ hmono o hrs,
    fun r s hrs ↦ ?_, ?_, fun r hr ↦ ?_, fun i ↦ ?_⟩
  · rw [← sub_le_iff_le_add]
    exact le_ciInf fun o ↦ sub_le_iff_le_add.mpr ((ciInf_le (hbdd s) o).trans (hlip o r s hrs))
  · exact le_antisymm ((ciInf_le (hbdd 0) none).trans (by simp [F])) (le_ciInf fun o ↦ hF0 o 0)
  · obtain ⟨δ, hδ, hi⟩ := h (r / 2) (half_pos hr)
    refine (lt_min (half_pos hr) hδ).trans_le (le_ciInf ?_)
    rintro (_ | i)
    · exact (min_le_left _ _).trans ((half_le_self hr.le).trans (le_max_left _ _))
    · rcases le_or_gt (r / 2) (a i) with hai | hai
      · exact (min_le_right _ _).trans ((hi i hai).trans
          (le_add_of_nonneg_right (le_max_right _ _)))
      · refine (min_le_left _ _).trans (le_trans ?_ (le_add_of_nonneg_left (hc i)))
        exact le_trans (by linarith) (le_max_left _ _)
  · exact (ciInf_le (hbdd _) (some i)).trans (by simp [F])

/-- **Class `𝒦` minorant.**  If `c i` is bounded away from `0` whenever `a i` is, then there is a
class `𝒦` function `α` with `α (a i) ≤ c i`. -/
theorem exists_isClassK_le (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ i, ε ≤ a i → δ ≤ c i) :
    ∃ α, IsClassK α ∧ ∀ i, α (a i) ≤ c i := by
  obtain ⟨g, hg, hlip, hg0, hgpos, hgc⟩ := exists_lipschitz_minorant a c hc h
  have hcont : Continuous g := by
    refine (LipschitzWith.of_le_add_mul 1 fun x y ↦ ?_).continuous
    rcases le_total x y with hxy | hxy
    · exact (hg hxy).trans (le_add_of_nonneg_right (by positivity))
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), NNReal.coe_one, one_mul]
      exact hlip y x hxy
  have hnn : ∀ r, 0 ≤ r → 0 ≤ g r := fun r hr ↦ hg0 ▸ hg hr
  have hq1 : ∀ r : ℝ, 0 ≤ r → r / (1 + r) ≤ 1 := fun r hr ↦
    (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨fun r ↦ g r * (r / (1 + r)), ⟨?_, ?_, by simp⟩, fun i ↦ ?_⟩
  · refine hcont.continuousOn.mul (continuousOn_id.div (by fun_prop) fun r hr ↦ ?_)
    have : (0 : ℝ) ≤ r := hr
    positivity
  · intro r hr s hs hrs
    have hr' : (0 : ℝ) ≤ r := hr
    have hs' : 0 < s := hr'.trans_lt hrs
    have hq : r / (1 + r) < s / (1 + s) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    calc g r * (r / (1 + r)) ≤ g s * (r / (1 + r)) :=
          mul_le_mul_of_nonneg_right (hg hrs.le) (by positivity)
      _ < g s * (s / (1 + s)) := mul_lt_mul_of_pos_left hq (hgpos s hs')
  · exact (mul_le_of_le_one_right (hnn _ (ha i)) (hq1 _ (ha i))).trans (hgc i)

/-- **Class `𝒦` majorant.**  If `b i` is bounded and small whenever `a i` is small, then there is a
class `𝒦` function `β` with `b i ≤ β (a i)`. -/
theorem exists_le_isClassK (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {M : ℝ} (hM : ∀ i, b i ≤ M)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ i, a i ≤ δ → b i ≤ ε) :
    ∃ β, IsClassK β ∧ ∀ i, b i ≤ β (a i) := by
  let F : Option ι → ℝ → ℝ := fun o r ↦ o.elim 0 fun i ↦ max (b i) 0 * min 1 (r / a i)
  have hF0 : ∀ o r, 0 ≤ r → 0 ≤ F o r := by
    rintro (_ | i) r hr
    · exact le_rfl
    · exact mul_nonneg (le_max_right _ _) (le_min zero_le_one (div_nonneg hr (ha i)))
  have hFM : ∀ o r, F o r ≤ max M 0 := by
    rintro (_ | i) r
    · exact le_max_right _ _
    · exact (mul_le_of_le_one_right (le_max_right _ _) (min_le_left _ _)).trans
        (max_le_max (hM i) le_rfl)
  have hbdd : ∀ r, BddAbove (range fun o ↦ F o r) := fun r ↦
    ⟨_, by rintro _ ⟨o, rfl⟩; exact hFM o r⟩
  have hmono : ∀ o r s, r ≤ s → F o r ≤ F o s := by
    rintro (_ | i) r s hrs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (div_le_div_of_nonneg_right hrs (ha i)))
        (le_max_right _ _)
  have hscale : ∀ o r s, 0 < r → r ≤ s → F o s ≤ s / r * F o r := by
    rintro (_ | i) r s hr hrs
    · simp [F]
    · have h1 : 1 ≤ s / r := (one_le_div hr).mpr hrs
      have h2 : min 1 (s / a i) ≤ s / r * min 1 (r / a i) := by
        rw [mul_min_of_nonneg _ _ (zero_le_one.trans h1), mul_one, div_mul_div_cancel₀ hr.ne']
        exact min_le_min h1 le_rfl
      calc max (b i) 0 * min 1 (s / a i) ≤ max (b i) 0 * (s / r * min 1 (r / a i)) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ = s / r * (max (b i) 0 * min 1 (r / a i)) := by ring
  let G : ℝ → ℝ := fun r ↦ ⨆ o, F o r
  have hG0 : ∀ r, 0 ≤ G r := fun r ↦ le_ciSup (hbdd r) none
  have hGmono : Monotone G := fun r s hrs ↦ ciSup_mono (hbdd s) fun o ↦ hmono o r s hrs
  have hGscale : ∀ r s, 0 < r → r ≤ s → G s ≤ s / r * G r := fun r s hr hrs ↦
    ciSup_le fun o ↦ (hscale o r s hr hrs).trans
      (mul_le_mul_of_nonneg_left (le_ciSup (hbdd r) o) (div_nonneg (hr.le.trans hrs) hr.le))
  have hGzero : G 0 = 0 := le_antisymm (ciSup_le (by rintro (_ | i) <;> simp [F])) (hG0 0)
  have hcont : ContinuousOn G (Ici 0) := by
    intro r hr
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from hr) with rfl | hr
    · rw [ContinuousWithinAt, hGzero]
      refine tendsto_order.mpr ⟨fun z hz ↦ Eventually.of_forall fun s ↦ hz.trans_le (hG0 s),
        fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hi⟩ := h (ε / 2) (half_pos hε)
      have hlim : Tendsto (fun s : ℝ ↦ max M 0 * (s / δ)) (𝓝[≥] 0) (𝓝 0) := by
        have : Continuous fun s : ℝ ↦ max M 0 * (s / δ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hlim.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with s hs hs0
      have hs0' : (0 : ℝ) ≤ s := hs0
      refine (ciSup_le ?_ : G s ≤ ε / 2).trans_lt (half_lt_self hε)
      rintro (_ | i)
      · exact (half_pos hε).le
      · rcases le_or_gt (a i) δ with hai | hai
        · exact (mul_le_of_le_one_right (le_max_right _ _) (min_le_left _ _)).trans
            (max_le (hi i hai) (half_pos hε).le)
        · refine le_trans ?_ hs.le
          exact mul_le_mul (max_le_max (hM i) le_rfl)
            ((min_le_right _ _).trans (div_le_div_of_nonneg_left hs0' hδ hai.le))
            (le_min zero_le_one (div_nonneg hs0' (ha i))) (le_max_right _ _)
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : Tendsto (fun s ↦ min 1 (s / r) * G r) (𝓝 r) (𝓝 (G r)) := by
        have : Continuous fun s ↦ min 1 (s / r) * G r := by fun_prop
        simpa [div_self hr.ne'] using this.tendsto r
      have h2 : Tendsto (fun s ↦ max 1 (s / r) * G r) (𝓝 r) (𝓝 (G r)) := by
        have : Continuous fun s ↦ max 1 (s / r) * G r := by fun_prop
        simpa [div_self hr.ne'] using this.tendsto r
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
      · filter_upwards [lt_mem_nhds hr] with s hs
        rcases le_total r s with hrs | hrs
        · exact (mul_le_of_le_one_left (hG0 r) (min_le_left _ _)).trans (hGmono hrs)
        · have h3 := hGscale s r hs hrs
          calc min 1 (s / r) * G r ≤ s / r * (r / s * G s) :=
                mul_le_mul (min_le_right _ _) h3 (hG0 r) (by positivity)
            _ = G s := by field_simp
      · filter_upwards with s
        rcases le_total r s with hrs | hrs
        · exact (hGscale r s hr hrs).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (hG0 r))
        · exact (hGmono hrs).trans (le_mul_of_one_le_left (hG0 r) (le_max_left _ _))
  refine ⟨fun r ↦ G r + r, ⟨hcont.add continuousOn_id, fun r _ s _ hrs ↦
    add_lt_add_of_le_of_lt (hGmono hrs.le) hrs, by simp [hGzero]⟩, fun i ↦ ?_⟩
  rcases eq_or_lt_of_le (ha i) with hai | hai
  · have hbi : b i ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨δ, hδ, hi⟩ := h ε hε
      linarith [hi i (by rw [← hai]; exact hδ.le)]
    exact hbi.trans (add_nonneg (hG0 _) (ha i))
  · refine le_trans ?_ (le_add_of_nonneg_right hai.le)
    refine le_trans ?_ (le_ciSup (hbdd (a i)) (some i))
    simp [F, div_self hai.ne']

end Envelopes

/-- **The scalar estimate behind input-to-state stability.**  If `v` is squeezed between class `𝒦`
functions of `d ∈ [0, R]` and decreases by `α₃(d)` up to an error `e` in each step, then
`d n ≤ β(d 0, n) + γ(e)`, where `β ∈ 𝒦ℒ` and `γ ∈ 𝒦` depend only on `α₁`, `α₂`, `α₃` and `R`. -/
theorem exists_iss_bound {α₁ α₂ α₃ : ℝ → ℝ} (h₁ : IsClassK α₁) (h₂ : IsClassK α₂) (h₃ : IsClassK α₃)
    (R : ℝ) :
    ∃ β γ, IsClassKL β ∧ IsClassK γ ∧ ∀ (d v : ℕ → ℝ) (e : ℝ) (n : ℕ), 0 ≤ e →
      (∀ k ≤ n, 0 ≤ d k ∧ d k ≤ R ∧ α₁ (d k) ≤ v k ∧ v k ≤ α₂ (d k)) →
      (∀ k < n, v (k + 1) ≤ v k - α₃ (d k) + e) → d n ≤ β (d 0) n + γ e := by
  -- a minorant of the decrease in terms of `v`
  obtain ⟨g, hg, hlip, hg0, hgpos, hgc⟩ := exists_lipschitz_minorant
    (fun p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.2 ≤ α₂ p.1} ↦ p.1.2) (fun p ↦ α₃ p.1.1)
    (fun p ↦ h₃.nonneg p.2.1) fun ε hε ↦ by
      obtain ⟨δ, hδ, hi⟩ := h₂.exists_le hε
      refine ⟨α₃ δ, h₃.pos hδ, fun p hp ↦ h₃.mono hδ.le (not_lt.mp fun hlt ↦ ?_)⟩
      exact absurd (hp.trans p.2.2) (not_le.mpr (hi _ p.2.1 hlt.le))
  have hgnn : ∀ r, 0 ≤ r → 0 ≤ g r := fun r hr ↦ hg0 ▸ hg hr
  obtain ⟨M, hM1, hMR⟩ : ∃ M : ℝ, 1 ≤ M ∧ α₂ R ≤ M :=
    ⟨max 1 (α₂ R), le_max_left _ _, le_max_right _ _⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hgle : ∀ r, 0 ≤ r → g r ≤ r := fun r hr ↦ by simpa [hg0] using hlip 0 r hr
  set κ : ℝ := 1 / (4 * M) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκM : κ * M = 1 / 4 := by rw [hκ]; field_simp
  -- the superadditive rate `ρ`
  let ρ : ℝ → ℝ := fun r ↦ κ * (r * g (min r M))
  have hmin : ∀ r, 0 ≤ r → 0 ≤ min r M := fun r hr ↦ le_min hr hM0
  have hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r := fun r hr ↦
    mul_nonneg hκ0.le (mul_nonneg hr (hgnn _ (hmin r hr)))
  have hρadd : ∀ a b, 0 ≤ a → 0 ≤ b → ρ a + ρ b ≤ ρ (a + b) := fun a b ha hb ↦ by
    have h1 : g (min a M) ≤ g (min (a + b) M) := hg (min_le_min (by linarith) le_rfl)
    have h2 : g (min b M) ≤ g (min (a + b) M) := hg (min_le_min (by linarith) le_rfl)
    have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
      (mul_le_mul_of_nonneg_left h2 hb)) hκ0.le
    simp only [ρ]
    linarith
  have hρlip : ∀ a b, 0 ≤ a → a ≤ b → ρ b - ρ a ≤ (b - a) / 2 := fun a b ha hab ↦ by
    have hb := ha.trans hab
    have h1 : (b - a) * g (min b M) ≤ (b - a) * M := mul_le_mul_of_nonneg_left
      ((hgle _ (hmin b hb)).trans (min_le_right _ _)) (sub_nonneg.mpr hab)
    have h2 : a * (g (min b M) - g (min a M)) ≤ M * (b - a) := by
      rcases le_total a M with haM | haM
      · have h3 := hlip (min a M) (min b M) (min_le_min hab le_rfl)
        have h4 : min b M - min a M ≤ b - a := by
          rw [min_eq_left haM]; linarith [min_le_left b M]
        have h5 : 0 ≤ g (min b M) - g (min a M) :=
          sub_nonneg.mpr (hg (min_le_min hab le_rfl))
        exact mul_le_mul haM (by linarith) h5 hM0
      · rw [min_eq_right haM, min_eq_right (haM.trans hab), sub_self, mul_zero]
        exact mul_nonneg hM0 (sub_nonneg.mpr hab)
    have h3 : ρ b - ρ a = κ * ((b - a) * g (min b M) + a * (g (min b M) - g (min a M))) := by
      simp only [ρ]; ring
    rw [h3]
    calc _ ≤ κ * ((b - a) * M + M * (b - a)) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hκ0.le
      _ = κ * M * (2 * (b - a)) := by ring
      _ = (b - a) / 2 := by rw [hκM]; ring
  have hgcont : Continuous g := by
    refine (LipschitzWith.of_le_add_mul 1 fun x y ↦ ?_).continuous
    rcases le_total x y with hxy | hxy
    · exact (hg hxy).trans (le_add_of_nonneg_right (by positivity))
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), NNReal.coe_one, one_mul]
      exact hlip y x hxy
  have hρcont : Continuous ρ := by fun_prop
  have hρzero : ρ 0 = 0 := by simp [ρ]
  have hρpos : ∀ r, 0 < r → 0 < ρ r := fun r hr ↦
    mul_pos hκ0 (mul_pos hr (hgpos _ (lt_min hr (zero_lt_one.trans_le hM1))))
  have hρK : IsClassK ρ := by
    refine ⟨hρcont.continuousOn, fun a ha b hb hab ↦ ?_, hρzero⟩
    have h1 := hρadd a (b - a) ha (sub_nonneg.mpr hab.le)
    rw [add_sub_cancel] at h1
    linarith [hρpos (b - a) (sub_pos.mpr hab)]
  have hρtop : Tendsto ρ atTop atTop := by
    have hg1 := hgpos 1 one_pos
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (mul_pos hκ0 hg1))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have : g 1 ≤ g (min r M) := hg (le_min hr hM1)
    calc κ * g 1 * r = κ * (r * g 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left this (zero_le_one.trans hr)) hκ0.le
  obtain ⟨ψ, hψ, hρψ⟩ := hρK.exists_rightInverse hρtop
  -- the undisturbed comparison system `T`
  let T : ℝ → ℝ := fun r ↦ r - ρ r
  have hT : IsClassK T := ⟨(continuous_id.sub hρcont).continuousOn, fun a ha b _ hab ↦ by
    have := hρlip a b ha hab.le
    change a - ρ a < b - ρ b
    linarith, by simp [T, hρzero]⟩
  have hTn : ∀ n, IsClassK (T^[n]) := fun n ↦ by
    induction n with
    | zero => exact IsClassK.id
    | succ n ih => rw [Function.iterate_succ']; exact hT.comp ih
  have hTle : ∀ r, 0 ≤ r → T r ≤ r := fun r hr ↦ sub_le_self _ (hρ0 r hr)
  have hTanti : ∀ r, 0 ≤ r → Antitone fun n ↦ T^[n] r := fun r hr ↦
    antitone_nat_of_succ_le fun n ↦ by
      rw [Function.iterate_succ_apply']; exact hTle _ ((hTn n).nonneg hr)
  have hTlim : ∀ r, 0 ≤ r → Tendsto (fun n ↦ T^[n] r) atTop (𝓝 0) := fun r hr ↦ by
    have hbd : BddBelow (range fun n ↦ T^[n] r) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (hTn n).nonneg hr⟩
    have hl := tendsto_atTop_ciInf (hTanti r hr) hbd
    set l := ⨅ n, T^[n] r
    have hl0 : 0 ≤ l := le_ciInf fun n ↦ (hTn n).nonneg hr
    have hfix : T l = l := by
      refine tendsto_nhds_unique ?_ (hl.comp (tendsto_add_atTop_nat 1))
      have : Tendsto (fun n ↦ T (T^[n] r)) atTop (𝓝 (T l)) :=
        ((continuous_id.sub hρcont).tendsto l).comp hl
      refine this.congr fun n ↦ ?_
      rw [Function.comp_apply, Function.iterate_succ_apply']
    have : l = 0 := by
      by_contra hne
      have := hρpos l (lt_of_le_of_ne hl0 (Ne.symm hne))
      simp only [T] at hfix
      linarith
    rwa [this] at hl
  -- a bound of `d` in terms of `v`
  obtain ⟨η, hη, hηd⟩ := exists_le_isClassK (fun p : Icc (0 : ℝ) R ↦ α₁ p) (fun p ↦ (p : ℝ))
    (fun p ↦ h₁.nonneg p.2.1) (fun p ↦ p.2.2) fun ε hε ↦
      ⟨α₁ ε, h₁.pos hε, fun p hp ↦ not_lt.mp fun hlt ↦
        absurd (h₁.strictMonoOn hε.le p.2.1 hlt) (not_lt.mpr hp)⟩
  refine ⟨fun r n ↦ η (2 * T^[n] (α₂ r)), fun e ↦ η (2 * ψ e), ⟨fun n ↦ ?_, fun r hr ↦ ?_,
    fun r hr ↦ ?_⟩, hη.comp (hψ.const_mul two_pos), fun d v e n he hb hdec ↦ ?_⟩
  · exact hη.comp (((hTn n).comp h₂).const_mul two_pos)
  · intro i j hij
    exact hη.mono (mul_nonneg zero_le_two ((hTn j).nonneg (h₂.nonneg hr)))
      (mul_le_mul_of_nonneg_left (hTanti _ (h₂.nonneg hr) hij) zero_le_two)
  · have h1 : Tendsto (fun n ↦ 2 * T^[n] (α₂ r)) atTop (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hTlim _ (h₂.nonneg hr)).const_mul 2, ?_⟩
      exact Eventually.of_forall fun n ↦ mul_nonneg zero_le_two ((hTn n).nonneg (h₂.nonneg hr))
    have h2 := (hη.continuousOn 0 self_mem_Ici).tendsto.comp h1
    rwa [hη.map_zero] at h2
  · have hE := hψ.nonneg he
    have hd0 := hb 0 (Nat.zero_le n)
    have hv : ∀ k ≤ n, v k ≤ T^[k] (α₂ (d 0)) + ψ e := by
      intro k
      induction k with
      | zero => exact fun _ ↦ hd0.2.2.2.trans (le_add_of_nonneg_right hE)
      | succ k ih =>
        intro hk
        obtain ⟨h1, h2, h3, h4⟩ := hb k (by lia)
        have hv0 : 0 ≤ v k := (h₁.nonneg h1).trans h3
        have hvM : v k ≤ M := h4.trans ((h₂.mono h1 h2).trans hMR)
        have hρg : ρ (v k) ≤ α₃ (d k) := by
          have h5 : g (v k) ≤ α₃ (d k) := hgc ⟨(d k, v k), h1, h4⟩
          refine le_trans ?_ h5
          have h6 : κ * v k ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hvM hκ0.le
            rw [hκM] at this
            linarith
          calc ρ (v k) = κ * v k * g (v k) := by simp only [ρ, min_eq_left hvM]; ring
            _ ≤ g (v k) := mul_le_of_le_one_left (hgnn _ hv0) h6
        have hY : 0 ≤ T^[k] (α₂ (d 0)) := (hTn k).nonneg (h₂.nonneg hd0.1)
        have h7 : T (v k) ≤ T (T^[k] (α₂ (d 0)) + ψ e) := hT.mono hv0 (ih (by lia))
        have h8 := hρadd _ _ hY hE
        have h9 := hdec k (by lia)
        rw [hρψ e he] at h8
        rw [Function.iterate_succ_apply']
        simp only [T] at h7 ⊢
        linarith
    obtain ⟨h1, h2, h3, h4⟩ := hb n le_rfl
    have hY : 0 ≤ T^[n] (α₂ (d 0)) := (hTn n).nonneg (h₂.nonneg hd0.1)
    calc d n ≤ η (α₁ (d n)) := hηd ⟨d n, h1, h2⟩
      _ ≤ η (T^[n] (α₂ (d 0)) + ψ e) := hη.mono (h₁.nonneg h1) (h3.trans (hv n le_rfl))
      _ ≤ _ := hη.add_le hY hE

end Papers.arxiv_2411_11610
