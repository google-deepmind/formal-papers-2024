module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan He, Charalambos D. Charalambous,
   Photios A. Stavrou, "A New Finite-Horizon Dynamic Programming Analysis of Nonanticipative
   Rate-Distortion Function for Markov Sources", arXiv:2411.11698 (v1),
   https://arxiv.org/abs/2411.11698. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11698.Defs
public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Structural Properties and Convexity of Finite-Horizon Nonanticipative Rate-Distortion

Formalization of the positive structural comparisons of Lemma 1, Theorem 2, and
Theorem 3 from Section III of `arXiv:2411.11698v1`.

## Main declarations

- Lemma 1 positive structural results:
  `Papers.arxiv_2411_11698.markovYDistortionSet_image_subset_causalDistortionSet`,
  `Papers.arxiv_2411_11698.condMutualInfoHistory_eq_threeLetter_zero`,
  `Papers.arxiv_2411_11698.condMutualInfoHistory_eq_threeLetter_one`,
  `Papers.arxiv_2411_11698.condMutualInfoHistory_le_threeLetter`,
  `Papers.arxiv_2411_11698.directedInfo_le_threeLetterDirectedInfo`,
  `Papers.arxiv_2411_11698.threeLetterNRDF`, `Papers.arxiv_2411_11698.threeLetterNRDF_def`,
  `Papers.arxiv_2411_11698.nrdf_le_threeLetterNRDF`,
  `Papers.arxiv_2411_11698.nrdf_eq_threeLetterNRDF_of_le_one`.
- Theorem 2 (sequential convexity): `Papers.arxiv_2411_11698.beliefCondMutualInfo_channelMix_le`,
  `Papers.arxiv_2411_11698.weightedBeliefCondMutualInfo_channelMix_le`,
  `Papers.arxiv_2411_11698.horizonBeliefCondMutualInfo` (`_def`),
  `Papers.arxiv_2411_11698.horizonBeliefCondMutualInfo_channelMix_le`.
- Theorem 3 (convexity of distortion sets): `Papers.arxiv_2411_11698.MarkovYChannelSeq.mix`
  (`_def`, `_init`, `_step`), `Papers.arxiv_2411_11698.beliefCondDistortion_channelMix`,
  `Papers.arxiv_2411_11698.channelMix_mem_beliefDistortionSet`,
  `Papers.arxiv_2411_11698.beliefDistortionSet` (`_def`),
  `Papers.arxiv_2411_11698.mem_beliefDistortionSet_iff`,
  `Papers.arxiv_2411_11698.channelMix_mem_beliefDistortionSet_horizon`,
  `Papers.arxiv_2411_11698.channelMix_mem_averagedDistortionSet`,
  `Papers.arxiv_2411_11698.channelMix_mem_averagedDistortion_of_perY`.

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{lemma:information-structure}`, `\eqref{NRDF-simplified}`, `\eqref{CondMI-3-letter}`:
  `markovYDistortionSet_image_subset_causalDistortionSet`,
  `condMutualInfoHistory_eq_threeLetter_zero`, `condMutualInfoHistory_eq_threeLetter_one`,
  `condMutualInfoHistory_le_threeLetter`, `directedInfo_le_threeLetterDirectedInfo`,
  `threeLetterNRDF`, `nrdf_le_threeLetterNRDF`, `nrdf_eq_threeLetterNRDF_of_le_one`.
- `\label{theorem:sequential-convexity}`, `\eqref{CondMI-stagewise}`,
  `\eqref{CondMI-fixed-y_pre}`: `beliefCondMutualInfo_channelMix_le`,
  `weightedBeliefCondMutualInfo_channelMix_le`, `horizonBeliefCondMutualInfo`,
  `horizonBeliefCondMutualInfo_channelMix_le`.
- `\label{theorem:convexity-set}`, `\eqref{DistortionSet-fixed-parameters}`:
  `MarkovYChannelSeq.mix`, `beliefCondDistortion_channelMix`,
  `channelMix_mem_beliefDistortionSet`, `beliefDistortionSet`,
  `channelMix_mem_beliefDistortionSet_horizon`, `channelMix_mem_averagedDistortionSet`,
  `channelMix_mem_averagedDistortion_of_perY`.

## Formalization notes

In `\label{lemma:information-structure}` (`\eqref{NRDF-simplified}`–`\eqref{CondMI-3-letter}`),
the paper asserts equality between `\eqref{NRDF}` and
$\min_{\tilde{\mathcal{Q}}_{[0,n]}(D)} \sum_{t=0}^n I(X_t; Y_t \mid Y_{t-1})$ and omits the
$\frac{1}{n+1}$ factor. Because $Y^n$ need not be first-order Markov, only
$I(X_t; Y_t \mid Y^{t-1}) \le I(X_t; Y_t \mid Y_{t-1})$ holds
(`condMutualInfoHistory_le_threeLetter`), with equality for $t \in \{0, 1\}$ and $n \le 1$
(`nrdf_eq_threeLetterNRDF_of_le_one`), while strict gaps and the full-infimum refutation are
proved in `InformationStructureDisproof.lean` (`lemma_informationStructure_standing_nonvacuous`,
`lemma_informationStructure_disproof`). See `Papers/arxiv_2411_11698/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

/-! ### 1. Structural Properties and Binary Markov Gap Example (Lemma 1) -/

section StructuralProperty

/-- Every feasible reproduction-Markov test channel embeds into the causal feasibility set
$\mathcal{Q}_{[0,n]}(D_0, \ldots, D_n)$ via `MarkovYChannelSeq.toCausal`. -/
theorem markovYDistortionSet_image_subset_causalDistortionSet
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    MarkovYChannelSeq.toCausal '' markovYDistortionSet src ρ D ⊆ causalDistortionSet src ρ D := by
  rintro _ ⟨M, hM, rfl⟩; exact hM

/-- At stage $t = 0$, the history-conditioned mutual information and three-letter mutual
information coincide identically: $I(X_0; Y_0 \mid Y^{-1}) = I(X_0; Y_0)$. -/
theorem condMutualInfoHistory_eq_threeLetter_zero
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    condMutualInfoHistory src Q 0 = condMutualInfoThreeLetter src Q 0 := rfl

private lemma pmf_fintype_sum_eq_one' {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe

private lemma stageMutualInfoNats_eq_channelMutualInfoNat {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : DiscreteChannel α β) :
    stageMutualInfoNats p W = channelMutualInfoNat p W := by
  rw [stageMutualInfoNats_eq_sum, channelMutualInfoNat_def]

private def finsetMixPMF {ι α : Type*} [Fintype α] (s : Finset ι)
    (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1) (p : ι → PMF α) : PMF α :=
  PMF.ofFintype (fun a ↦ ∑ i ∈ s, (w i : ℝ≥0∞) * p i a) (by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, pmf_fintype_sum_eq_one', mul_one]
    have hcoe : (∑ i ∈ s, (w i : ℝ≥0∞)) = ((∑ i ∈ s, w i : ℝ≥0) : ℝ≥0∞) := by simp
    rw [hcoe, hw, ENNReal.coe_one])

private lemma finsetMixPMF_apply {ι α : Type*} [Fintype α] (s : Finset ι)
    (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1) (p : ι → PMF α) (a : α) :
    finsetMixPMF s w hw p a = ∑ i ∈ s, (w i : ℝ≥0∞) * p i a := rfl

private lemma sum_mul_channelMutualInfo_le_finsetMix {ι α β : Type*}
    [Fintype α] [Fintype β] (s : Finset ι) :
    ∀ (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1) (p : ι → PMF α) (W : DiscreteChannel α β),
      ∑ i ∈ s, (w i : ℝ) * channelMutualInfo (p i) W ≤
        channelMutualInfo (finsetMixPMF s w hw p) W := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w hw; simp at hw
  | @insert a s has ih =>
    intro w hw p W
    have hw_ins : w a + ∑ i ∈ s, w i = 1 := (Finset.sum_insert has).symm.trans hw
    set b : ℝ≥0 := ∑ i ∈ s, w i with hb_def
    rw [Finset.sum_insert has]
    by_cases hb0 : b = 0
    · have hw0 : ∀ i ∈ s, w i = 0 := Finset.sum_eq_zero_iff.mp (hb_def.symm.trans hb0)
      have hwa : w a = 1 := by simpa [hb0] using hw_ins
      have hmix : finsetMixPMF (insert a s) w hw p = p a := by
        ext x; rw [finsetMixPMF_apply, Finset.sum_insert has, hwa, ENNReal.coe_one, one_mul,
          Finset.sum_eq_zero (fun i hi ↦ by simp [hw0 i hi]), add_zero]
      rw [hmix, Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi], hwa, NNReal.coe_one,
        one_mul, add_zero]
    · let w' : ι → ℝ≥0 := fun i ↦ w i / b
      have hw' : ∑ i ∈ s, w' i = 1 := by simp_rw [w', ← Finset.sum_div, ← hb_def, div_self hb0]
      have hmix : finsetMixPMF (insert a s) w hw p =
          (p a).mix hw_ins (finsetMixPMF s w' hw' p) := by
        ext x; rw [finsetMixPMF_apply, Finset.sum_insert has, PMF.mix_apply, finsetMixPMF_apply,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc]; congr 1; exact_mod_cast (mul_div_cancel₀ (w i) hb0).symm
      have hih := mul_le_mul_of_nonneg_left (ih w' hw' p W) b.coe_nonneg
      have hsum : (b : ℝ) * ∑ i ∈ s, (w' i : ℝ) * channelMutualInfo (p i) W =
          ∑ i ∈ s, (w i : ℝ) * channelMutualInfo (p i) W := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [w', ← mul_assoc, mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hb0)]
      rw [hmix]; exact (add_le_add_right (hsum ▸ hih) _).trans
        (add_mul_channelMutualInfo_le_mix hw_ins (p a) (finsetMixPMF s w' hw' p) W)

private lemma rec_symm_rec {ι : Type*} {A : ι → Type*} {a b : ι} (h : a = b) (u : A b) :
    h ▸ (h.symm ▸ u) = u := by subst h; rfl

private lemma rec_eq_iff {ι : Type*} {A : ι → Type*} {a b : ι} (h : a = b) (u : A a) (v : A b) :
    (h ▸ u = v) ↔ (u = h.symm ▸ v) := by subst h; rfl

private lemma eq_rec_const {ι β : Type*} {a b : ι} (h : a = b) (x : β) :
    @Eq.rec ι a (fun _ _ ↦ β) x b h = x := by subst h; rfl

private def ofStageZero {m : ℕ} {Y : Fin (m + 2) → Type*}
    (y : Y (0 : Fin (m + 1)).castSucc) : PrefixTuple Y (0 : Fin (m + 1)).1 := y

private lemma stepAt_fin_symm_src {n : ℕ} {X : Fin (n + 1) → Type*} [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) (k : Fin n) (xPrev : X (stageFin n k.1)) (xNext : X k.succ) :
    src.stepAt k.1 xPrev ((stageFin_succ k).symm ▸ xNext) =
      src.step k ((stageFin_castSucc k) ▸ xPrev) xNext := by
  rw [MarkovSource.stepAt_fin, rec_symm_rec]

private lemma stepAt_fin_symm_causal {n : ℕ} {X Y : Fin (n + 1) → Type*} [∀ t, Nonempty (Y t)]
    (Q : CausalChannelSeq n X Y) (k : Fin n) (yPrev : PrefixTuple Y k.1)
    (xNext : X k.succ) (yNext : Y k.succ) :
    Q.stepAt k.1 yPrev ((stageFin_succ k).symm ▸ xNext) ((stageFin_succ k).symm ▸ yNext) =
      Q.step k yPrev xNext yNext := by
  rw [CausalChannelSeq.stepAt_fin, rec_symm_rec, rec_symm_rec]

private lemma stageYMarginalPMF_castSucc_eq_sum_set
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Finite (X t)] [∀ t, Nonempty (X t)] [∀ t, Finite (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (k : Fin n) (yLast : Y k.castSucc) (s : Finset (PrefixTuple Y k.1))
    (hs : ∀ yPrev, yPrev ∈ s ↔ (stageFin_castSucc k) ▸ yPrev.last = yLast) :
    stageYMarginalPMF src Q k.castSucc yLast = ∑ yPrev ∈ s, historyYPrefixPMF src Q k yPrev := by
  classical
  let _ : ∀ t, Fintype (X t) := fun t ↦ Fintype.ofFinite (X t)
  let _ : ∀ t, Fintype (Y t) := fun t ↦ Fintype.ofFinite (Y t)
  have hs_eq : s = Finset.univ.filter (fun p : PrefixTuple Y k.1 ↦
      (stageFin_castSucc k) ▸ p.last = yLast) := by ext p; simp [hs]
  rw [hs_eq, stageYMarginalPMF_castSucc_apply, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun yPrev _ ↦ ?_
  split_ifs with hy <;> [rw [historyYPrefixPMF_apply_eq_sum]; simp]

private lemma sum_threeLetter_num_eq {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (k : Fin n) (yLast : Y k.castSucc) (xNext : X k.succ) (yNext : Y k.succ)
    (s : Finset (PrefixTuple Y k.1))
    (hs : ∀ yPrev, yPrev ∈ s ↔ (stageFin_castSucc k) ▸ yPrev.last = yLast) :
    (∑ z : PrefixTuple X (k.1 + 1) × PrefixTuple Y (k.1 + 1),
      let _ := Classical.propDecidable
        ((stageFin_castSucc k) ▸ z.2.init.last = yLast ∧
          (stageFin_succ k) ▸ z.1.last = xNext ∧ (stageFin_succ k) ▸ z.2.last = yNext)
      if (stageFin_castSucc k) ▸ z.2.init.last = yLast ∧
          (stageFin_succ k) ▸ z.1.last = xNext ∧ (stageFin_succ k) ▸ z.2.last = yNext then
        jointPrefixPMF src Q (k.1 + 1) z else 0) =
      ∑ yPrev ∈ s, ∑ xPrev : PrefixTuple X k.1, jointPrefixPMF src Q k.1 (xPrev, yPrev) *
        (src.step k ((stageFin_castSucc k) ▸ xPrev.last) xNext * Q.step k yPrev xNext yNext) := by
  classical
  let xN' : X (stageFin n (k.1 + 1)) := (stageFin_succ k).symm ▸ xNext
  let yN' : Y (stageFin n (k.1 + 1)) := (stageFin_succ k).symm ▸ yNext
  have hs_eq : s = Finset.univ.filter (fun p : PrefixTuple Y k.1 ↦
      (stageFin_castSucc k) ▸ p.last = yLast) := by ext p; simp [hs]
  rw [hs_eq, Fintype.sum_prod_type, Finset.sum_comm,
    show ∀ f : PrefixTuple Y (k.1 + 1) → ℝ≥0∞,
        (∑ y, f y) = ∑ yp : PrefixTuple Y k.1, ∑ yN, f (PrefixTuple.cons yp yN) from
      fun _ ↦ Fintype.sum_prod_type _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun yPrev _ ↦ (Fintype.sum_eq_single yN' fun yN hyN ↦ ?_).trans ?_
  · exact Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h <;>
        [exact False.elim (hyN ((rec_eq_iff (stageFin_succ k) yN yNext).mp h.2.2)); rfl]
  · simp_rw [show ∀ f : PrefixTuple X (k.1 + 1) → ℝ≥0∞,
        (∑ x, f x) = ∑ xp : PrefixTuple X k.1, ∑ xN, f (PrefixTuple.cons xp xN) from
      fun _ ↦ Fintype.sum_prod_type _]
    split_ifs with hyP
    · refine Finset.sum_congr rfl fun xPrev _ ↦
        (Fintype.sum_eq_single xN' fun xN hxN ↦ ?_).trans ?_
      · split_ifs with h <;>
          [exact False.elim (hxN ((rec_eq_iff (stageFin_succ k) xN xNext).mp h.2.1)); rfl]
      · have hx1 : (stageFin_succ k) ▸ (PrefixTuple.cons xPrev xN').last = xNext :=
          (rec_eq_iff (stageFin_succ k) xN' xNext).mpr rfl
        have hy1 : (stageFin_succ k) ▸ (PrefixTuple.cons yPrev yN').last = yNext :=
          (rec_eq_iff (stageFin_succ k) yN' yNext).mpr rfl
        split_ifs with h
        · rw [jointPrefixPMF_succ_apply, stepAt_fin_symm_src, stepAt_fin_symm_causal]
        · exact False.elim (h ⟨hyP, hx1, hy1⟩)
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h <;> [exact False.elim (hyP h.1); rfl]

private lemma threeLetterCondPairPMF_eq_channelJointPMF_of_const
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (k : Fin n) (yLast : Y k.castSucc) (hy : stageYMarginalPMF src Q k.castSucc yLast ≠ 0)
    (W : DiscreteChannel (X k.succ) (Y k.succ))
    (hW : ∀ yPrev : PrefixTuple Y k.1, (stageFin_castSucc k) ▸ yPrev.last = yLast →
      Q.step k yPrev = W)
    (s : Finset (PrefixTuple Y k.1))
    (hs : ∀ yPrev, yPrev ∈ s ↔ (stageFin_castSucc k) ▸ yPrev.last = yLast) :
    let w : PrefixTuple Y k.1 → ℝ≥0 := fun yPrev ↦
      (historyYPrefixPMF src Q k yPrev).toNNReal /
        (stageYMarginalPMF src Q k.castSucc yLast).toNNReal
    ∃ hw : ∑ yPrev ∈ s, w yPrev = 1,
      threeLetterCondPairPMF src Q k yLast = channelJointPMF
        (finsetMixPMF s w hw (fun yPrev ↦ historyCondInputPMF src Q k yPrev)) W := by
  classical
  let S := stageYMarginalPMF src Q k.castSucc yLast
  let w : PrefixTuple Y k.1 → ℝ≥0 :=
    fun yPrev ↦ (historyYPrefixPMF src Q k yPrev).toNNReal / S.toNNReal
  have hS_top : S ≠ ∞ := (stageYMarginalPMF src Q k.castSucc).apply_ne_top yLast
  have hS_nn : S.toNNReal ≠ 0 := fun h0 ↦
    hy (by change S = 0; rw [← ENNReal.coe_toNNReal hS_top, h0, ENNReal.coe_zero])
  have hw : ∑ yPrev ∈ s, w yPrev = 1 := by
    simp_rw [w, ← Finset.sum_div]
    rw [← ENNReal.toNNReal_sum fun yPrev _ ↦ (historyYPrefixPMF src Q k).apply_ne_top yPrev,
      ← stageYMarginalPMF_castSucc_eq_sum_set src Q k yLast s hs, div_self hS_nn]
  refine ⟨hw, ?_⟩; ext ⟨xNext, yNext⟩
  rw [threeLetterCondPairPMF_apply_of_ne_zero _ _ k hy xNext yNext, channelJointPMF_apply,
    finsetMixPMF_apply, Finset.sum_mul, sum_threeLetter_num_eq src Q k yLast xNext yNext s hs,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun yPrev hyPrev ↦ ?_
  rw [hW yPrev ((hs yPrev).mp hyPrev)]
  by_cases hyP0 : historyYPrefixPMF src Q k yPrev = 0
  · have hj0 (xP : PrefixTuple X k.1) : jointPrefixPMF src Q k.1 (xP, yPrev) = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun xp ↦ jointPrefixPMF src Q k.1 (xp, yPrev))
        (fun _ _ ↦ zero_le) (Finset.mem_univ xP)).trans_eq
        ((historyYPrefixPMF_apply_eq_sum src Q k yPrev).symm.trans hyP0)) zero_le
    have hw0 : (w yPrev : ℝ≥0∞) = 0 := by simp [w, hyP0]
    rw [hw0, zero_mul, zero_mul, Finset.sum_eq_zero fun xP _ ↦ by rw [hj0 xP, zero_mul],
      zero_mul]
  · have hpy_top : historyYPrefixPMF src Q k yPrev ≠ ∞ :=
      (historyYPrefixPMF src Q k).apply_ne_top yPrev
    have hw_coe : (w yPrev : ℝ≥0∞) = historyYPrefixPMF src Q k yPrev * S⁻¹ := by
      dsimp [w]; rw [ENNReal.coe_div hS_nn, ENNReal.coe_toNNReal hpy_top,
        ENNReal.coe_toNNReal hS_top, div_eq_mul_inv]
    rw [hw_coe, historyCondInputPMF_apply_of_ne_zero _ _ k hyP0 xNext, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
    rw [div_eq_mul_inv]
    calc jointPrefixPMF src Q k.1 (xPrev, yPrev) *
            (src.step k ((stageFin_castSucc k) ▸ xPrev.last) xNext * W xNext yNext) * S⁻¹
        = historyYPrefixPMF src Q k yPrev * (historyYPrefixPMF src Q k yPrev)⁻¹ *
            (jointPrefixPMF src Q k.1 (xPrev, yPrev) *
              (src.step k ((stageFin_castSucc k) ▸ xPrev.last) xNext * W xNext yNext) * S⁻¹) := by
          rw [ENNReal.mul_inv_cancel hyP0 hpy_top, one_mul]
      _ = _ := by ring

/-- At stage $t = 1$, since $Y^0 = (Y_0)$, the history-conditioned mutual information
$I(X_1; Y_1 \mid Y^0)$ and three-letter mutual information $I(X_1; Y_1 \mid Y_0)$ coincide. -/
theorem condMutualInfoHistory_eq_threeLetter_one
    {m : ℕ} {X Y : Fin (m + 2) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource (m + 1) X) (Q : CausalChannelSeq (m + 1) X Y) :
    condMutualInfoHistory src Q (1 : Fin (m + 2)) =
      condMutualInfoThreeLetter src Q (1 : Fin (m + 2)) := by
  change condMutualInfoHistory src Q (0 : Fin (m + 1)).succ =
    condMutualInfoThreeLetter src Q (0 : Fin (m + 1)).succ
  rw [condMutualInfoHistory_succ, condMutualInfoThreeLetter_succ]
  refine Finset.sum_congr rfl fun (y₀ : Y (0 : Fin (m + 1)).castSucc) _ ↦ ?_
  let yP : PrefixTuple Y (0 : Fin (m + 1)).1 := ofStageZero y₀
  have hh0' : historyYPrefixPMF src Q (0 : Fin (m + 1)) yP =
      stageYMarginalPMF src Q (0 : Fin (m + 1)).castSucc y₀ := by
    change historyYPrefixPMF src Q 0 yP = stageYMarginalPMF src Q 0 y₀
    rw [historyYPrefixPMF_def, stageYMarginalPMF_def, stagePairPMF_zero]; rfl
  change (historyYPrefixPMF src Q 0 yP).toReal * _ =
    (stageYMarginalPMF src Q (0 : Fin (m + 1)).castSucc y₀).toReal * _
  rw [hh0']
  by_cases hy₀ : stageYMarginalPMF src Q (0 : Fin (m + 1)).castSucc y₀ = 0
  · rw [hy₀, ENNReal.toReal_zero, zero_mul, zero_mul]
  · congr 1
    have h0_eq : stageFin_castSucc (0 : Fin (m + 1)) = rfl := Subsingleton.elim _ _
    have hs : ∀ yPrev : PrefixTuple Y (0 : Fin (m + 1)).1,
        yPrev ∈ ({yP} : Finset (PrefixTuple Y (0 : Fin (m + 1)).1)) ↔
          (stageFin_castSucc (0 : Fin (m + 1))) ▸ yPrev.last = y₀ := fun yPrev ↦ by
      rw [Finset.mem_singleton, h0_eq]; exact ⟨fun heq ↦ heq ▸ rfl, fun heq ↦ heq⟩
    obtain ⟨hw, hpair⟩ := threeLetterCondPairPMF_eq_channelJointPMF_of_const src Q 0 y₀ hy₀
      (Q.step 0 yP) (fun yPrev hyP ↦ by rw [Finset.mem_singleton.mp ((hs yPrev).mpr hyP)]) {yP} hs
    have hw1 : (historyYPrefixPMF src Q 0 yP).toNNReal /
        (stageYMarginalPMF src Q (0 : Fin (m + 1)).castSucc y₀).toNNReal = 1 := by
      simpa only [Finset.sum_singleton] using hw
    have hmix_eq : finsetMixPMF ({yP} : Finset (PrefixTuple Y (0 : Fin (m + 1)).1)) _ hw
        (fun yPrev ↦ historyCondInputPMF src Q 0 yPrev) = historyCondInputPMF src Q 0 yP := by
      ext x; rw [finsetMixPMF_apply, Finset.sum_singleton, hw1, ENNReal.coe_one, one_mul]
    rw [hmix_eq] at hpair; dsimp only
    let _ : MeasurableSpace (X (Fin.succ 0)) := ⊤; let _ : MeasurableSpace (Y (Fin.succ 0)) := ⊤
    have _ : MeasurableSingletonClass (X (Fin.succ 0)) := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass (Y (Fin.succ 0)) := ⟨fun _ ↦ trivial⟩
    rw [hpair, toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
      stageMutualInfoNats_eq_channelMutualInfoNat]; rfl

/-- Stagewise inequality between history-conditioned mutual information and three-letter
conditional mutual information for every reproduction-Markov test channel:
$I(X_t; Y_t \mid Y^{t-1}) \le I(X_t; Y_t \mid Y_{t-1})$ for all $t \in \mathbb{N}_0^n$. -/
theorem condMutualInfoHistory_le_threeLetter
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (M : MarkovYChannelSeq n X Y) (t : Fin (n + 1)) :
    condMutualInfoHistory src M.toCausal t ≤ condMutualInfoThreeLetter src M.toCausal t := by
  classical
  refine Fin.cases (condMutualInfoHistory_eq_threeLetter_zero src M.toCausal).le (fun k ↦ ?_) t
  rw [condMutualInfoHistory_succ, condMutualInfoThreeLetter_succ]
  simp_rw [M.toCausal_step]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (PrefixTuple Y k.1))
    (fun yPrev : PrefixTuple Y k.1 ↦ (stageFin_castSucc k) ▸ yPrev.last)
    (fun yPrev ↦ (historyYPrefixPMF src M.toCausal k yPrev).toReal *
      stageMutualInfoNats (historyCondInputPMF src M.toCausal k yPrev)
        (M.step k ((stageFin_castSucc k) ▸ yPrev.last)))]
  refine Finset.sum_le_sum fun yLast _ ↦ ?_
  let fiber := Finset.univ.filter
    (fun p : PrefixTuple Y k.1 ↦ (stageFin_castSucc k) ▸ p.last = yLast)
  have hfiber : ∀ p, p ∈ fiber ↔ (stageFin_castSucc k) ▸ p.last = yLast := fun _ ↦ by simp [fiber]
  by_cases hy : stageYMarginalPMF src M.toCausal k.castSucc yLast = 0
  · have hsum0 : ∑ yPrev ∈ fiber, (historyYPrefixPMF src M.toCausal k yPrev).toReal *
        stageMutualInfoNats (historyCondInputPMF src M.toCausal k yPrev)
          (M.step k ((stageFin_castSucc k) ▸ yPrev.last)) = 0 :=
      Finset.sum_eq_zero fun yPrev hyPrev ↦ by
        have hle := (Finset.single_le_sum (f := fun yp ↦ historyYPrefixPMF src M.toCausal k yp)
          (fun _ _ ↦ zero_le) hyPrev).trans_eq
          (stageYMarginalPMF_castSucc_eq_sum_set src M.toCausal k yLast fiber hfiber).symm
        simp [le_antisymm (hle.trans_eq hy) zero_le]
    dsimp only [fiber] at hsum0; simp [hy, hsum0]
  · obtain ⟨hw, hpair⟩ := threeLetterCondPairPMF_eq_channelJointPMF_of_const src M.toCausal k yLast
      hy (M.step k yLast) (fun yPrev hyP ↦ by rw [M.toCausal_step, hyP]) fiber hfiber
    let S := stageYMarginalPMF src M.toCausal k.castSucc yLast
    let w : PrefixTuple Y k.1 → ℝ≥0 := fun yPrev ↦
      (historyYPrefixPMF src M.toCausal k yPrev).toNNReal / S.toNNReal
    have hS_pos : 0 < S.toReal :=
      ENNReal.toReal_pos hy ((stageYMarginalPMF src M.toCausal k.castSucc).apply_ne_top yLast)
    have hmi_eq :
        (let _ : MeasurableSpace (X k.succ) := ⊤; let _ : MeasurableSpace (Y k.succ) := ⊤
         (mutualInfo (threeLetterCondPairPMF src M.toCausal k yLast).toMeasure).toReal) =
          Real.log 2 * channelMutualInfo
            (finsetMixPMF fiber w hw (fun yPrev ↦ historyCondInputPMF src M.toCausal k yPrev))
            (M.step k yLast) := by
      dsimp only; let _ : MeasurableSpace (X k.succ) := ⊤; let _ : MeasurableSpace (Y k.succ) := ⊤
      have _ : MeasurableSingletonClass (X k.succ) := ⟨fun _ ↦ trivial⟩
      have _ : MeasurableSingletonClass (Y k.succ) := ⟨fun _ ↦ trivial⟩
      rw [hpair, toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
        channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_mul_channelMutualInfo_le_finsetMix fiber w hw
        (fun yPrev ↦ historyCondInputPMF src M.toCausal k yPrev) (M.step k yLast))
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) hS_pos.le
    rw [hmi_eq]; refine le_trans ?_ hmul
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun yPrev hyPrev ↦ le_of_eq ?_
    rw [stageMutualInfoNats_def, (hfiber yPrev).mp hyPrev]; dsimp [w]
    change (historyYPrefixPMF src M.toCausal k yPrev).toReal * (Real.log 2 * _) =
      S.toReal * (Real.log 2 * (((historyYPrefixPMF src M.toCausal k yPrev).toReal / S.toReal) * _))
    rw [mul_left_comm (Real.log 2), ← mul_assoc S.toReal, mul_div_cancel₀ _ hS_pos.ne']

/-- For every reproduction-Markov test channel $\{P_t(y_t \mid y_{t-1}, x_t)\}$, directed
information is bounded above by the three-letter directed information sum:
$I(X^n \to Y^n) \le \sum_{t=0}^n I(X_t; Y_t \mid Y_{t-1})$. -/
theorem directedInfo_le_threeLetterDirectedInfo
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (M : MarkovYChannelSeq n X Y) :
    directedInfo src M.toCausal ≤ threeLetterDirectedInfo src M.toCausal :=
  Finset.sum_le_sum fun t _ ↦ condMutualInfoHistory_le_threeLetter src M t

/-- Three-letter optimization objective over reproduction-Markov test channels
$\frac{1}{n + 1} \inf_{\tilde{\mathcal{Q}}_{[0,n]}(D)} \sum_{t=0}^n I(X_t; Y_t \mid Y_{t-1})$
(`arXiv:2411.11698v1`, Eq. `\eqref{NRDF-simplified}` with the missing $\frac{1}{n+1}$ factor). -/
@[expose] def threeLetterNRDF
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * sInf ((fun M : MarkovYChannelSeq n X Y ↦
    threeLetterDirectedInfo src M.toCausal) '' markovYDistortionSet src ρ D)

/-- Definitional unfolding of `threeLetterNRDF`. -/
lemma threeLetterNRDF_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    threeLetterNRDF src ρ D = (1 / ((n : ℝ) + 1)) * sInf ((fun M : MarkovYChannelSeq n X Y ↦
      threeLetterDirectedInfo src M.toCausal) '' markovYDistortionSet src ρ D) := rfl

/-- The nonanticipative rate-distortion function is always bounded above by `threeLetterNRDF`
whenever $\tilde{\mathcal{Q}}_{[0,n]}(D)$ is nonempty. -/
theorem nrdf_le_threeLetterNRDF {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ)
    (hne : (markovYDistortionSet src ρ D).Nonempty) :
    nrdf src ρ D ≤ threeLetterNRDF src ρ D := by
  rw [nrdf_def, threeLetterNRDF_def]
  have hbdd : BddBelow ((fun Q ↦ directedInfo src Q) '' causalDistortionSet src ρ D) :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact directedInfo_nonneg src Q⟩
  refine mul_le_mul_of_nonneg_left (le_csInf (hne.image _) ?_) (by positivity)
  rintro _ ⟨M, hM, rfl⟩
  exact (csInf_le hbdd ⟨M.toCausal, hM, rfl⟩).trans (directedInfo_le_threeLetterDirectedInfo src M)

private lemma causalChannelSeq_eq_of_fields {n : ℕ} {X Y : Fin (n + 1) → Type*}
    {Q₁ Q₂ : CausalChannelSeq n X Y} (h0 : Q₁.init = Q₂.init)
    (hs : ∀ t y, Q₁.step t y = Q₂.step t y) : Q₁ = Q₂ := by
  cases Q₁; cases Q₂; congr 1; funext t y; exact hs t y

/-- For horizons $n \le 1$, every causal channel is reproduction-Markov and
`directedInfo` equals `threeLetterDirectedInfo`, so `nrdf` coincides unconditionally with
`threeLetterNRDF`. -/
theorem nrdf_eq_threeLetterNRDF_of_le_one
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) (hn : n ≤ 1) :
    nrdf src ρ D = threeLetterNRDF src ρ D := by
  rw [nrdf_def, threeLetterNRDF_def]; congr 2
  have hmem : ∀ Q : CausalChannelSeq n X Y, ∃ M : MarkovYChannelSeq n X Y, M.toCausal = Q := by
    intro Q; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨⟨Q.init, fun t ↦ Fin.elim0 t⟩, causalChannelSeq_eq_of_fields rfl fun t ↦ Fin.elim0 t⟩
    · refine ⟨⟨Q.init, fun t y₀ ↦ (Fin.eq_zero t).symm ▸
          Q.step 0 (ofStageZero (congrArg Fin.castSucc (Fin.eq_zero t) ▸ y₀))⟩,
        causalChannelSeq_eq_of_fields rfl fun t yPrev ↦ ?_⟩
      have ht : t = 0 := Fin.eq_zero t; subst ht
      rw [MarkovYChannelSeq.toCausal_step, show stageFin_castSucc (0 : Fin 1) = rfl from
        Subsingleton.elim _ _]; rfl
  have hdi : ∀ Q : CausalChannelSeq n X Y, directedInfo src Q = threeLetterDirectedInfo src Q := by
    intro Q; rw [directedInfo_def, threeLetterDirectedInfo_def]
    refine Finset.sum_congr rfl fun ⟨tv, htv⟩ _ ↦ ?_
    rcases (show tv = 0 ∨ tv = 1 by omega) with rfl | rfl
    · exact condMutualInfoHistory_eq_threeLetter_zero src Q
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;>
        [omega; exact condMutualInfoHistory_eq_threeLetter_one src Q]
  ext r; constructor
  · rintro ⟨Q, hQ, rfl⟩; obtain ⟨M, rfl⟩ := hmem Q; exact ⟨M, hQ, (hdi M.toCausal).symm⟩
  · rintro ⟨M, hM, rfl⟩; exact ⟨M.toCausal, hM, hdi M.toCausal⟩

end StructuralProperty

/-! ### 2. Convexity of Stagewise Conditional Mutual Information (Theorem 1) -/

section SequentialConvexity

private lemma stageMutualInfoNats_channelMix_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) {a b : ℝ≥0} (hab : a + b = 1) (W₁ W₂ : DiscreteChannel α β) :
    stageMutualInfoNats p (channelMix hab W₁ W₂) ≤
      (a : ℝ) * stageMutualInfoNats p W₁ + (b : ℝ) * stageMutualInfoNats p W₂ := by
  simp only [stageMutualInfoNats_def]
  simpa [mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left
    (channelMutualInfo_channelMix_le hab p W₁ W₂) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- Stagewise belief-conditioned mutual information (`\eqref{CondMI-stagewise}`) is convex with
respect to the test channel $P_t(y_t \mid y_{t-1}, x_t)$ for a fixed source and belief state
(Theorem 2). -/
theorem beliefCondMutualInfo_channelMix_le {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ W₂ : DiscreteChannel (X t.succ) (Y t.succ)) :
    beliefCondMutualInfo src t belief (channelMix hab W₁ W₂) ≤
      (a : ℝ) * beliefCondMutualInfo src t belief W₁ +
        (b : ℝ) * beliefCondMutualInfo src t belief W₂ :=
  stageMutualInfoNats_channelMix_le (beliefPredictedInput src t belief) hab W₁ W₂

/-- Nonnegative $P_t(y_{t-1})$-weighted finite-horizon sum of stagewise belief-conditioned mutual
informations for $t \in \{1, \ldots, n\}$ is convex with respect to the test channels
$\{P_t(y_t \mid y_{t-1}, x_t)\}$ (Theorem 2). -/
theorem weightedBeliefCondMutualInfo_channelMix_le {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (weight : (t : Fin n) → Y t.castSucc → ℝ)
    (hweight : ∀ (t : Fin n) (y : Y t.castSucc), 0 ≤ weight t y)
    {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ W₂ : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    (∑ t : Fin n, ∑ y : Y t.castSucc,
        weight t y * beliefCondMutualInfo src t (belief t y) (channelMix hab (W₁ t y) (W₂ t y))) ≤
      (a : ℝ) * (∑ t : Fin n, ∑ y : Y t.castSucc,
          weight t y * beliefCondMutualInfo src t (belief t y) (W₁ t y)) +
        (b : ℝ) * (∑ t : Fin n, ∑ y : Y t.castSucc,
          weight t y * beliefCondMutualInfo src t (belief t y) (W₂ t y)) := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  simpa [mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left
    (beliefCondMutualInfo_channelMix_le src t (belief t y) hab (W₁ t y) (W₂ t y)) (hweight t y)

/-- Full-horizon $P_t(y_{t-1})$-weighted conditional mutual information sum
(`\eqref{CondMI-fixed-y_pre}`), combining the stage $t = 0$ mutual information $I(X_0; Y_0)$ with
the weighted sum over stages $t \in \mathrm{Fin}\,n$ and past reproductions $y_{t-1}$. -/
@[expose] def horizonBeliefCondMutualInfo {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (weight : (t : Fin n) → Y t.castSucc → ℝ) (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  stageMutualInfoNats src.init W₀ +
    ∑ t : Fin n, ∑ y : Y t.castSucc, weight t y * beliefCondMutualInfo src t (belief t y) (W t y)

/-- Definitional unfolding of `horizonBeliefCondMutualInfo`. -/
lemma horizonBeliefCondMutualInfo_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (weight : (t : Fin n) → Y t.castSucc → ℝ) (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    horizonBeliefCondMutualInfo src belief weight W₀ W = stageMutualInfoNats src.init W₀ +
      ∑ t : Fin n, ∑ y : Y t.castSucc,
        weight t y * beliefCondMutualInfo src t (belief t y) (W t y) := rfl

/-- Full-horizon belief-conditioned mutual information (`\eqref{CondMI-fixed-y_pre}`), including
the $t = 0$ stage $I(X_0; Y_0)$, is convex with respect to the full channel sequence
$(W_0, \{W_{t+1}(\cdot \mid y_t, \cdot)\})$ whenever the weights $P_{t+1}(y_t)$ are nonnegative
(Theorem 2). -/
theorem horizonBeliefCondMutualInfo_channelMix_le {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (weight : (t : Fin n) → Y t.castSucc → ℝ)
    (hweight : ∀ (t : Fin n) (y : Y t.castSucc), 0 ≤ weight t y)
    {a b : ℝ≥0} (hab : a + b = 1) (W₀₁ W₀₂ : DiscreteChannel (X 0) (Y 0))
    (W₁ W₂ : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    horizonBeliefCondMutualInfo src belief weight (channelMix hab W₀₁ W₀₂)
        (fun t y ↦ channelMix hab (W₁ t y) (W₂ t y)) ≤
      (a : ℝ) * horizonBeliefCondMutualInfo src belief weight W₀₁ W₁ +
        (b : ℝ) * horizonBeliefCondMutualInfo src belief weight W₀₂ W₂ := by
  simp only [horizonBeliefCondMutualInfo_def]
  linarith [stageMutualInfoNats_channelMix_le src.init hab W₀₁ W₀₂,
    weightedBeliefCondMutualInfo_channelMix_le src belief weight hweight hab W₁ W₂]

end SequentialConvexity

/-! ### 3. Convexity of Belief-Conditioned Distortion Constraint Sets (Theorem 3) -/

section ConvexityOfDistortionSet

private lemma convex_le_of_le {a b : ℝ≥0} (hab : a + b = 1) {x y d : ℝ}
    (hx : x ≤ d) (hy : y ≤ d) : (a : ℝ) * x + (b : ℝ) * y ≤ d := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  linarith [mul_le_mul_of_nonneg_left hx a.coe_nonneg, mul_le_mul_of_nonneg_left hy b.coe_nonneg,
    show (a : ℝ) * d + (b : ℝ) * d = d by rw [← add_mul, hab_r, one_mul]]

/-- Pointwise convex mixture `a M₁ + b M₂` of two reproduction-Markov test channels. -/
@[expose] def MarkovYChannelSeq.mix {n : ℕ} {X Y : Fin (n + 1) → Type*}
    {a b : ℝ≥0} (hab : a + b = 1) (M₁ M₂ : MarkovYChannelSeq n X Y) :
    MarkovYChannelSeq n X Y where
  init := channelMix hab M₁.init M₂.init
  step t y := channelMix hab (M₁.step t y) (M₂.step t y)

/-- Definitional unfolding of `MarkovYChannelSeq.mix`. -/
lemma MarkovYChannelSeq.mix_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    {a b : ℝ≥0} (hab : a + b = 1) (M₁ M₂ : MarkovYChannelSeq n X Y) :
    MarkovYChannelSeq.mix hab M₁ M₂ = {
      init := channelMix hab M₁.init M₂.init
      step := fun t y ↦ channelMix hab (M₁.step t y) (M₂.step t y) } := rfl

/-- Initial stage channel of a convex mixture `MarkovYChannelSeq.mix hab M₁ M₂`. -/
@[simp, grind =] lemma MarkovYChannelSeq.mix_init {n : ℕ} {X Y : Fin (n + 1) → Type*}
    {a b : ℝ≥0} (hab : a + b = 1) (M₁ M₂ : MarkovYChannelSeq n X Y) :
    (MarkovYChannelSeq.mix hab M₁ M₂).init = channelMix hab M₁.init M₂.init := rfl

/-- Transition channel at `(t, y)` of a convex mixture `MarkovYChannelSeq.mix hab M₁ M₂`. -/
@[simp, grind =] lemma MarkovYChannelSeq.mix_step {n : ℕ} {X Y : Fin (n + 1) → Type*}
    {a b : ℝ≥0} (hab : a + b = 1) (M₁ M₂ : MarkovYChannelSeq n X Y)
    (t : Fin n) (y : Y t.castSucc) :
    (MarkovYChannelSeq.mix hab M₁ M₂).step t y = channelMix hab (M₁.step t y) (M₂.step t y) := rfl

/-- Stagewise conditional distortion
$\mathbb{E}^{P_{t+1}^o}\{\rho_{t+1}(X_{t+1}, Y_{t+1}) \mid Y_t = y_t\}$ is affine with respect to
convex combinations of test channels. -/
theorem beliefCondDistortion_channelMix {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ W₂ : DiscreteChannel (X t.succ) (Y t.succ)) :
    beliefCondDistortion src ρ t belief (channelMix hab W₁ W₂) =
      (a : ℝ) * beliefCondDistortion src ρ t belief W₁ +
        (b : ℝ) * beliefCondDistortion src ρ t belief W₂ := by
  simp only [beliefCondDistortion_def, channelMix_apply, PMF.mix_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun xN _ ↦ Finset.sum_congr rfl fun yN _ ↦ ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₁ xN).apply_ne_top yN))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₂ xN).apply_ne_top yN)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]; ring

/-- The stagewise belief-conditioned distortion constraint set
$\{W : \mathbb{E}^{P_{t+1}^o}\{\rho_{t+1}(X_{t+1}, Y_{t+1}) \mid Y_t = y_t\} \le
D_{t+1}[y_t, P_{t+1}^o]\}$ (`\eqref{DistortionSet-fixed-parameters}`) is convex (Theorem 3). -/
theorem channelMix_mem_beliefDistortionSet {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (D_stage : ℝ) {a b : ℝ≥0} (hab : a + b = 1)
    {W₁ W₂ : DiscreteChannel (X t.succ) (Y t.succ)}
    (hW₁ : beliefCondDistortion src ρ t belief W₁ ≤ D_stage)
    (hW₂ : beliefCondDistortion src ρ t belief W₂ ≤ D_stage) :
    beliefCondDistortion src ρ t belief (channelMix hab W₁ W₂) ≤ D_stage := by
  rw [beliefCondDistortion_channelMix]; exact convex_le_of_le hab hW₁ hW₂

/-- Full-horizon belief-conditioned distortion constraint set
$\tilde{Q}_{[0,n]}(D_0, D_1[y_0, P_1^o], \ldots, D_n[y_{n-1}, P_n^o])$
(`\eqref{DistortionSet-fixed-parameters}`) for a fixed belief trajectory `belief` and per-stage /
per-$y_{t-1}$ distortion thresholds `D₀`, `D_stage`. -/
@[expose] def beliefDistortionSet {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ) : Set (MarkovYChannelSeq n X Y) :=
  { M | (∑ x : X 0, ∑ y : Y 0, (src.init x).toReal * (M.init x y).toReal * ρ 0 x y ≤ D₀) ∧
      ∀ (t : Fin n) (y : Y t.castSucc),
        beliefCondDistortion src ρ t (belief t y) (M.step t y) ≤ D_stage t y }

/-- Definitional unfolding of `beliefDistortionSet`. -/
lemma beliefDistortionSet_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ) :
    beliefDistortionSet src ρ belief D₀ D_stage =
      { M | (∑ x : X 0, ∑ y : Y 0, (src.init x).toReal * (M.init x y).toReal * ρ 0 x y ≤ D₀) ∧
          ∀ (t : Fin n) (y : Y t.castSucc),
            beliefCondDistortion src ρ t (belief t y) (M.step t y) ≤ D_stage t y } := rfl

/-- Membership characterization for `beliefDistortionSet`. -/
@[simp, grind =] theorem mem_beliefDistortionSet_iff {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] {src : MarkovSource n X}
    {ρ : DistortionFamily n X Y} {belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc)}
    {D₀ : ℝ} {D_stage : (t : Fin n) → Y t.castSucc → ℝ} {M : MarkovYChannelSeq n X Y} :
    M ∈ beliefDistortionSet src ρ belief D₀ D_stage ↔
      (∑ x : X 0, ∑ y : Y 0, (src.init x).toReal * (M.init x y).toReal * ρ 0 x y ≤ D₀) ∧
        ∀ (t : Fin n) (y : Y t.castSucc),
          beliefCondDistortion src ρ t (belief t y) (M.step t y) ≤ D_stage t y := Iff.rfl

/-- Convexity of the full-horizon belief-conditioned distortion constraint set
`beliefDistortionSet` (`\eqref{DistortionSet-fixed-parameters}`) under `MarkovYChannelSeq.mix`
(Theorem 3). -/
theorem channelMix_mem_beliefDistortionSet_horizon {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    {a b : ℝ≥0} (hab : a + b = 1) {M₁ M₂ : MarkovYChannelSeq n X Y}
    (hM₁ : M₁ ∈ beliefDistortionSet src ρ belief D₀ D_stage)
    (hM₂ : M₂ ∈ beliefDistortionSet src ρ belief D₀ D_stage) :
    MarkovYChannelSeq.mix hab M₁ M₂ ∈ beliefDistortionSet src ρ belief D₀ D_stage := by
  rw [mem_beliefDistortionSet_iff] at hM₁ hM₂ ⊢
  refine ⟨?_, fun t y ↦ channelMix_mem_beliefDistortionSet src ρ t (belief t y) (D_stage t y)
    hab (hM₁.2 t y) (hM₂.2 t y)⟩
  have hlin := expectedDistortion_channelMix hab src.init M₁.init M₂.init (ρ 0)
  simp only [expectedDistortion_def] at hlin
  rw [MarkovYChannelSeq.mix_init, hlin]
  exact convex_le_of_le hab hM₁.1 hM₂.1

/-- Averaging the stagewise belief-conditioned distortion constraints over
$y_{t-1} \in \mathcal{Y}_{t-1}$ with arbitrary weights `weight` preserves convexity of the
averaged constraint set (Theorem 3). -/
theorem channelMix_mem_averagedDistortionSet {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) (belief : Y t.castSucc → PMF (X t.castSucc))
    (weight : Y t.castSucc → ℝ) (D_t : ℝ) {a b : ℝ≥0} (hab : a + b = 1)
    {W₁ W₂ : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)}
    (hW₁ : ∑ y : Y t.castSucc, weight y * beliefCondDistortion src ρ t (belief y) (W₁ y) ≤ D_t)
    (hW₂ : ∑ y : Y t.castSucc, weight y * beliefCondDistortion src ρ t (belief y) (W₂ y) ≤ D_t) :
    (∑ y : Y t.castSucc,
        weight y * beliefCondDistortion src ρ t (belief y) (channelMix hab (W₁ y) (W₂ y))) ≤
      D_t := by
  have hlin : (∑ y : Y t.castSucc,
      weight y * beliefCondDistortion src ρ t (belief y) (channelMix hab (W₁ y) (W₂ y))) =
      (a : ℝ) * (∑ y, weight y * beliefCondDistortion src ρ t (belief y) (W₁ y)) +
      (b : ℝ) * (∑ y, weight y * beliefCondDistortion src ρ t (belief y) (W₂ y)) := by
    simp_rw [beliefCondDistortion_channelMix, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hlin]; exact convex_le_of_le hab hW₁ hW₂

/-- Passing from fixed-belief per-$y_{t-1}$ distortion bounds (`beliefDistortionSet`) with
nonnegative marginal weights `weight t y ≥ 0` summing against `D_stage t y` to at most `D_avg t`
establishes feasibility of convex mixtures in the $y_{t-1}$-averaged constraint set
(Theorem 3). -/
theorem channelMix_mem_averagedDistortion_of_perY {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (weight : (t : Fin n) → Y t.castSucc → ℝ)
    (hweight : ∀ (t : Fin n) (y : Y t.castSucc), 0 ≤ weight t y)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ) (D_avg : Fin n → ℝ)
    (hD : ∀ t : Fin n, ∑ y : Y t.castSucc, weight t y * D_stage t y ≤ D_avg t)
    {a b : ℝ≥0} (hab : a + b = 1) {M₁ M₂ : MarkovYChannelSeq n X Y}
    (hM₁ : M₁ ∈ beliefDistortionSet src ρ belief D₀ D_stage)
    (hM₂ : M₂ ∈ beliefDistortionSet src ρ belief D₀ D_stage) :
    (∑ x : X 0, ∑ y : Y 0, (src.init x).toReal *
        ((MarkovYChannelSeq.mix hab M₁ M₂).init x y).toReal * ρ 0 x y ≤ D₀) ∧
      ∀ t : Fin n, (∑ y : Y t.castSucc, weight t y * beliefCondDistortion src ρ t (belief t y)
          ((MarkovYChannelSeq.mix hab M₁ M₂).step t y)) ≤ D_avg t := by
  have hmix := mem_beliefDistortionSet_iff.mp
    (channelMix_mem_beliefDistortionSet_horizon src ρ belief D₀ D_stage hab hM₁ hM₂)
  refine ⟨hmix.1, fun t ↦ (Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (hmix.2 t y) (hweight t y)).trans (hD t)⟩

end ConvexityOfDistortionSet

end Papers.arxiv_2411_11698
