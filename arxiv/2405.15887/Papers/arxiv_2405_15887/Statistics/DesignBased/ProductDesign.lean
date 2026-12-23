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

public import Papers.arxiv_2405_15887.Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Papers.arxiv_2405_15887.Statistics.DesignBased.Designs
public import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Statistics of independent coins

Under a product design, statistics that read disjoint sets of coordinates are independent. This
file proves the consequences used for local statistics of a Bernoulli design.

## Main results

* `E_mul_of_disjoint`: `E[FG] = E[F] E[G]` when `F` and `G` read disjoint coordinate sets.
* `pow_le_Pr_of_agree`: an event that contains every assignment agreeing with `ω₀` on `S` has
  probability at least `q^|S|`, when each coin side has probability at least `q`.
* `mcdiarmid`: the bounded-differences inequality for a Bernoulli design, from PaperLib.
* `Var_avg_le`: the variance of an average of `n` local statistics is at most `K V / n`.
* `Pr_avg_dev_le`: an average of `n` bounded local statistics has sub-Gaussian deviations.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset MeasureTheory Causalean.Experimentation.DesignBased

namespace Statistics.DesignBased

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- `F` depends only on the coordinates in `S`. -/
def ReadsOnly {β : Type*} (S : Finset C) (F : (C → Bool) → β) : Prop :=
  ∀ ω ω' : C → Bool, (∀ k ∈ S, ω k = ω' k) → F ω = F ω'

/-! ### Independence across disjoint coordinates -/

/-- `v` on `S` and `w` off `S`. -/
def mergeOn (S : Finset C) (v w : C → Bool) : C → Bool := fun k => if k ∈ S then v k else w k

/-- Swapping the coordinates outside `S` of two assignments. -/
def swapOff (S : Finset C) : ((C → Bool) × (C → Bool)) ≃ ((C → Bool) × (C → Bool)) where
  toFun x := (mergeOn S x.1 x.2, mergeOn S x.2 x.1)
  invFun x := (mergeOn S x.1 x.2, mergeOn S x.2 x.1)
  left_inv x := by
    ext k <;> by_cases h : k ∈ S <;> simp [mergeOn, h]
  right_inv x := by
    ext k <;> by_cases h : k ∈ S <;> simp [mergeOn, h]

/-- **Statistics of disjoint coordinates factor in expectation.** -/
theorem E_mul_of_disjoint (D : C → FiniteDesign Bool) {S T : Finset C} (hST : Disjoint S T)
    {F G : (C → Bool) → ℝ} (hF : ReadsOnly S F) (hG : ReadsOnly T G) :
    (prodDesign D).E (fun ω => F ω * G ω) = (prodDesign D).E F * (prodDesign D).E G := by
  set P := prodDesign D with hP
  have hp : ∀ v w : C → Bool, P.p (mergeOn S v w) * P.p (mergeOn S w v) = P.p v * P.p w := by
    intro v w
    simp only [hP, prodDesign, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    by_cases h : k ∈ S <;> simp [mergeOn, h, mul_comm]
  have hFm : ∀ v w, F (mergeOn S v w) = F v := fun v w =>
    hF _ _ fun k hk => by simp [mergeOn, hk]
  have hGm : ∀ v w, G (mergeOn S v w) = G w := fun v w =>
    hG _ _ fun k hk => by simp [mergeOn, disjoint_right.mp hST hk]
  have h1 : P.E (fun ω => F ω * G ω)
      = ∑ x : (C → Bool) × (C → Bool), P.p x.1 * P.p x.2 * (F x.1 * G x.1) := by
    rw [Fintype.sum_prod_type]
    unfold FiniteDesign.E
    refine sum_congr rfl fun v _ => ?_
    calc P.p v * (F v * G v) = (∑ w, P.p w) * (P.p v * (F v * G v)) := by rw [P.p_sum, one_mul]
      _ = _ := by rw [sum_mul]; exact sum_congr rfl fun w _ => by ring
  have h2 : P.E F * P.E G
      = ∑ x : (C → Bool) × (C → Bool), P.p x.1 * P.p x.2 * (F x.1 * G x.2) := by
    rw [Fintype.sum_prod_type]
    unfold FiniteDesign.E
    rw [sum_mul_sum]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  rw [h1, h2, ← Equiv.sum_comp (swapOff S)]
  refine sum_congr rfl fun x _ => ?_
  change P.p (mergeOn S x.1 x.2) * P.p (mergeOn S x.2 x.1)
    * (F (mergeOn S x.1 x.2) * G (mergeOn S x.1 x.2)) = _
  rw [hp, hFm, hGm]

/-! ### A floor on the probability of a local event -/

/-- If each coordinate takes each value with probability at least `q ≥ 0`, an event that contains
every assignment agreeing with `ω₀` on `S` has probability at least `q^|S|`. -/
theorem pow_le_Pr_of_agree (D : C → FiniteDesign Bool) {q : ℝ} (hq : 0 ≤ q)
    (hD : ∀ k b, q ≤ (D k).p b) (S : Finset C) (ω₀ : C → Bool) (A : (C → Bool) → Prop)
    [DecidablePred A] (hA : ∀ ω, (∀ k ∈ S, ω k = ω₀ k) → A ω) :
    q ^ S.card ≤ (prodDesign D).Pr A := by
  classical
  have h1 : ∑ ω : C → Bool, ∏ k, ((D k).p (ω k) * if k ∈ S → ω k = ω₀ k then 1 else 0)
      = ∏ k, ∑ b, ((D k).p b * if k ∈ S → b = ω₀ k then 1 else 0) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have h2 : q ^ S.card ≤ ∏ k, ∑ b, ((D k).p b * if k ∈ S → b = ω₀ k then 1 else 0) := by
    have : q ^ S.card = ∏ k, if k ∈ S then q else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [this]
    refine Finset.prod_le_prod₀ (fun k _ => by split_ifs <;> [exact hq; norm_num]) fun k _ => ?_
    by_cases hk : k ∈ S
    · simp only [hk, ite_true, forall_true_left, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ]
      exact hD k _
    · simp [hk, (D k).p_sum, -Fintype.univ_bool]
  refine h2.trans (h1.symm.le.trans ?_)
  unfold FiniteDesign.Pr FiniteDesign.E
  refine sum_le_sum fun ω _ => ?_
  rw [prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ ((prodDesign D).p_nonneg ω)
  unfold FiniteDesign.ind
  by_cases hω : ∀ k ∈ S, ω k = ω₀ k
  · rw [ite_eq_left (hA ω hω)]
    exact (prod_eq_one fun k _ => ite_eq_left (hω k)).le
  · push Not at hω
    obtain ⟨k, hk, hne⟩ := hω
    rw [prod_eq_zero (mem_univ k) (by simp [hk, hne])]
    split_ifs <;> norm_num

/-! ### Bounded differences -/

/-- The law of one coordinate, as a measure. -/
noncomputable def coordMeasure (D : FiniteDesign Bool) : Measure Bool :=
  ∑ b, ENNReal.ofReal (D.p b) • Measure.dirac b

lemma coordMeasure_singleton (D : FiniteDesign Bool) (b : Bool) :
    coordMeasure D {b} = ENNReal.ofReal (D.p b) := by
  cases b <;> simp [coordMeasure]

instance (D : FiniteDesign Bool) : IsProbabilityMeasure (coordMeasure D) := by
  constructor
  have h : (Set.univ : Set Bool) = ((univ : Finset Bool) : Set Bool) := coe_univ.symm
  rw [h, ← sum_measure_singleton]
  simp only [coordMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => D.p_nonneg b, D.p_sum, ENNReal.ofReal_one]

lemma pi_real_singleton (D : C → FiniteDesign Bool) (ω : C → Bool) :
    (Measure.pi fun k => coordMeasure (D k)).real {ω} = (prodDesign D).p ω := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact prod_congr rfl fun k _ => by
    rw [coordMeasure_singleton, ENNReal.toReal_ofReal ((D k).p_nonneg _)]

/-- Expectations under the product design are integrals under the product measure. -/
lemma integral_pi_eq_E (D : C → FiniteDesign Bool) (F : (C → Bool) → ℝ) :
    ∫ ω, F ω ∂(Measure.pi fun k => coordMeasure (D k)) = (prodDesign D).E F := by
  rw [integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun ω _ => by rw [pi_real_singleton, smul_eq_mul]

/-- **McDiarmid's inequality for independent coins**, transferred from PaperLib. -/
theorem mcdiarmid (D : C → FiniteDesign Bool) {F : (C → Bool) → ℝ} {c : C → ℝ}
    (hF : ProbabilityTheory.HasBoundedDifferences F c) {t : ℝ} (ht : 0 ≤ t) :
    (prodDesign D).Pr (fun ω => t ≤ |F ω - (prodDesign D).E F|)
      ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ k, c k ^ 2) := by
  classical
  have h := hF.measureReal_abs_sub_integral_ge_le (fun k => coordMeasure (D k))
    (measurable_of_finite F) ht
  rw [integral_pi_eq_E] at h
  refine le_of_eq_of_le ?_ h
  unfold FiniteDesign.Pr
  rw [← integral_pi_eq_E]
  have : FiniteDesign.ind (fun ω => t ≤ |F ω - (prodDesign D).E F|)
      = Set.indicator {ω | t ≤ |F ω - (prodDesign D).E F|} 1 := by
    funext ω; simp [FiniteDesign.ind, Set.indicator_apply]
  rw [this, integral_indicator_one (Set.toFinite _).measurableSet]

/-! ### Averages of local statistics -/

section Local

variable {U : Type*} [Fintype U] (S : U → Finset C)

/-- The units whose statistic reads coordinate `k`. -/
def readers (k : C) : Finset U := univ.filter fun i => k ∈ S i

omit [Fintype C] in
/-- If each statistic reads at most `s` coordinates and each coordinate is read by at most `L`
statistics, each statistic shares a coordinate with at most `s L` of them. -/
lemma card_not_disjoint_le {s L : ℕ} (hs : ∀ i, (S i).card ≤ s)
    (hL : ∀ k, (readers S k).card ≤ L) (i : U) :
    (univ.filter fun j => ¬ Disjoint (S i) (S j)).card ≤ s * L := by
  classical
  calc _ ≤ ((S i).biUnion (readers S)).card := by
        refine card_le_card fun j hj => ?_
        obtain ⟨k, hk, hk'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
        exact mem_biUnion.mpr ⟨k, hk, by simp [readers, hk']⟩
    _ ≤ ∑ k ∈ S i, (readers S k).card := card_biUnion_le
    _ ≤ (S i).card * L := by
        rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun k _ => hL k
    _ ≤ s * L := Nat.mul_le_mul_right _ (hs i)

/-- **Variance of an average of local statistics.** If statistic `i` reads only `S i`, has second
moment at most `V`, and shares a coordinate with at most `K` statistics, then the average over the
`n` units has variance at most `K V / n`. -/
theorem Var_avg_le [Nonempty U] (D : C → FiniteDesign Bool) (X : U → (C → Bool) → ℝ)
    (hX : ∀ i, ReadsOnly (S i) (X i)) {V : ℝ} {K : ℕ}
    (hV : ∀ i, (prodDesign D).E (fun ω => X i ω ^ 2) ≤ V)
    (hK : ∀ i, (univ.filter fun j => ¬ Disjoint (S i) (S j)).card ≤ K) :
    (prodDesign D).Var (fun ω => (1 / (Fintype.card U : ℝ)) * ∑ i, X i ω)
      ≤ K * V / Fintype.card U := by
  classical
  set P := prodDesign D
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  let Z : U → (C → Bool) → ℝ := fun i ω => X i ω - P.E (X i)
  have hconst : ∀ c : ℝ, P.E (fun _ => c) = c := fun c => by
    unfold FiniteDesign.E; rw [← sum_mul, P.p_sum, one_mul]
  have hZ2 : ∀ i, P.E (fun ω => Z i ω ^ 2) ≤ V := by
    intro i
    have : P.E (fun ω => Z i ω ^ 2) = P.E (fun ω => X i ω ^ 2) - P.E (X i) ^ 2 := by
      have e : (fun ω => Z i ω ^ 2)
          = fun ω => (X i ω ^ 2 - 2 * P.E (X i) * X i ω) + P.E (X i) ^ 2 := by
        funext ω; simp only [Z]; ring
      rw [e, P.E_add, P.E_sub, P.E_const_mul, hconst]; ring
    rw [this]; linarith [hV i, sq_nonneg (P.E (X i))]
  have hV0 : 0 ≤ V := by
    obtain ⟨i⟩ := ‹Nonempty U›
    refine le_trans ?_ (hZ2 i)
    exact sum_nonneg fun ω _ => mul_nonneg (P.p_nonneg ω) (sq_nonneg _)
  have hcov : ∀ i j, P.E (fun ω => Z i ω * Z j ω) ≤ if Disjoint (S i) (S j) then 0 else V := by
    intro i j
    split_ifs with hd
    · have hr : ∀ i, ReadsOnly (S i) (Z i) := fun i ω ω' h => by
        simp only [Z, hX i ω ω' h]
      have h0 : ∀ i, P.E (Z i) = 0 := fun i => by
        rw [show Z i = fun ω => X i ω - P.E (X i) from rfl, P.E_sub, hconst, sub_self]
      rw [E_mul_of_disjoint D hd (hr i) (hr j)]
      change P.E (Z i) * P.E (Z j) ≤ 0
      rw [h0, zero_mul]
    · calc P.E (fun ω => Z i ω * Z j ω)
          ≤ P.E (fun ω => (1 / 2) * Z i ω ^ 2 + (1 / 2) * Z j ω ^ 2) :=
            P.E_mono fun ω => by nlinarith [sq_nonneg (Z i ω - Z j ω)]
        _ ≤ V := by rw [P.E_add, P.E_const_mul, P.E_const_mul]; linarith [hZ2 i, hZ2 j]
  have hmean : P.E (fun ω => (1 / (Fintype.card U : ℝ)) * ∑ i, X i ω)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, P.E (X i) := by rw [P.E_const_mul, P.E_sum]
  unfold FiniteDesign.Var
  rw [hmean]
  have hsq : (fun ω => ((1 / (Fintype.card U : ℝ)) * ∑ i, X i ω
        - (1 / (Fintype.card U : ℝ)) * ∑ i, P.E (X i)) ^ 2)
      = fun ω => (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j, Z i ω * Z j ω := by
    funext ω
    rw [← mul_sub, ← sum_sub_distrib, mul_pow, sq (∑ i, _), sum_mul_sum]
  rw [hsq, P.E_const_mul, P.E_sum]
  simp only [P.E_sum]
  calc (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j, P.E (fun ω => Z i ω * Z j ω)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ _i : U, (K : ℝ) * V := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
        refine (sum_le_sum fun j _ => hcov i j).trans ?_
        rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK i) hV0
    _ = K * V / Fintype.card U := by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- **Concentration of an average of local statistics.** If statistic `i` reads only `S i` and is
bounded by `B`, each reads between one and `s` coordinates, and each coordinate is read by at most
`L` statistics, then the average over the `n` units deviates from its mean by `t` with probability
at most `2 exp(−n t² / (2 B² L s))`. -/
theorem Pr_avg_dev_le [Nonempty U] (D : C → FiniteDesign Bool) (X : U → (C → Bool) → ℝ)
    (hX : ∀ i, ReadsOnly (S i) (X i)) {B : ℝ} (hB : 0 < B) (hXB : ∀ i ω, |X i ω| ≤ B)
    (hne : ∀ i, (S i).Nonempty) {s L : ℕ} (hs0 : 0 < s) (hL0 : 0 < L)
    (hs : ∀ i, (S i).card ≤ s) (hL : ∀ k, (readers S k).card ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    (prodDesign D).Pr (fun ω => t ≤ |(1 / (Fintype.card U : ℝ)) * ∑ i, X i ω
        - (prodDesign D).E (fun ω => (1 / (Fintype.card U : ℝ)) * ∑ i, X i ω)|)
      ≤ 2 * Real.exp (-(Fintype.card U * t ^ 2 / (2 * B ^ 2 * L * s))) := by
  classical
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card U : ℝ) with hndef
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
  let c : C → ℝ := fun k => 2 * B / n * (readers S k).card
  have hbd : ProbabilityTheory.HasBoundedDifferences
      (fun ω : C → Bool => (1 / n) * ∑ i, X i ω) c := by
    rw [ProbabilityTheory.hasBoundedDifferences_iff]
    intro k x x' hxx
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / n)]
    have : ∀ i, |X i x - X i x'| ≤ if k ∈ S i then 2 * B else 0 := by
      intro i
      split_ifs with hk
      · have h1 := abs_le.mp (hXB i x); have h2 := abs_le.mp (hXB i x')
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [hX i x x' fun j hj => hxx j fun h => hk (h ▸ hj), sub_self, abs_zero]
    calc 1 / n * |∑ i, (X i x - X i x')| ≤ 1 / n * ∑ i, if k ∈ S i then 2 * B else 0 :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => this i))
            (by positivity)
      _ = c k := by
          simp only [c, readers]
          rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have hcount : ∑ k, ((readers S k).card : ℝ) ≤ n * s := by
    have : ∑ k, (readers S k).card = ∑ i, (S i).card := by
      simp only [readers, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp
    calc ∑ k, ((readers S k).card : ℝ) = ((∑ i, (S i).card : ℕ) : ℝ) := by
          rw [← this]; push_cast; rfl
      _ ≤ ((∑ _i : U, s : ℕ) : ℝ) := by exact_mod_cast sum_le_sum fun i _ => hs i
      _ = n * s := by simp [hndef]
  have hc : ∑ k, c k ^ 2 ≤ 4 * B ^ 2 * L * s / n := by
    calc ∑ k, c k ^ 2 ≤ ∑ k, (2 * B / n) ^ 2 * L * (readers S k).card := by
          refine sum_le_sum fun k _ => ?_
          have h1 : ((readers S k).card : ℝ) ≤ L := by exact_mod_cast hL k
          have h2 : (0 : ℝ) ≤ (readers S k).card := Nat.cast_nonneg _
          simp only [c]
          rw [mul_pow, sq ((readers S k).card : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) (by positivity)
      _ = (2 * B / n) ^ 2 * L * ∑ k, ((readers S k).card : ℝ) := by rw [mul_sum]
      _ ≤ (2 * B / n) ^ 2 * L * (n * s) := mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = _ := by field_simp; ring
  refine (mcdiarmid D hbd ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hpos : 0 < ∑ k, c k ^ 2 := by
    obtain ⟨i⟩ := ‹Nonempty U›
    obtain ⟨k, hk⟩ := hne i
    refine sum_pos' (fun k _ => sq_nonneg _) ⟨k, mem_univ k, ?_⟩
    have : (0 : ℝ) < (readers S k).card := by
      exact_mod_cast card_pos.mpr ⟨i, by simp [readers, hk]⟩
    simp only [c]; positivity
  rw [neg_mul, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hpos]
  calc n * t ^ 2 * ∑ k, c k ^ 2 ≤ n * t ^ 2 * (4 * B ^ 2 * L * s / n) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * t ^ 2 * (2 * B ^ 2 * L * s) := by field_simp; ring

end Local

end Statistics.DesignBased

end Papers.arxiv_2405_15887
