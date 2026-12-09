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

public import Papers.arxiv_2411_11698.StructuralConvexity
public import PaperLib.InformationTheory.RateDistortion.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strict Three-Letter Gap and Full-Infimum Refutation of Lemma 1

Formal counterexamples and full-infimum refutation for Lemma 1
(`\label{lemma:information-structure}`, Eqs. `\eqref{NRDF-simplified}`–`\eqref{CondMI-3-letter}`)
of `arXiv:2411.11698v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_11698.noiselessBinaryMarkovSourceTwo` (`_def`),
  `Papers.arxiv_2411_11698.noiselessSkipMiddleChannel` (`_def`),
  `Papers.arxiv_2411_11698.exists_markovYChannel_strict_gap`: minimal $n = 2$ binary Markov
  source and reproduction-Markov test channel exhibiting $I(X^n \to Y^n) < \sum_{t=0}^n
  I(X_t; Y_t \mid Y_{t-1})$.
- `Papers.arxiv_2411_11698.strictGapSource` (`_def`),
  `Papers.arxiv_2411_11698.strictGapDistortion` (`_def`),
  `Papers.arxiv_2411_11698.strictGapThreshold` (`_def`),
  `Papers.arxiv_2411_11698.lemma_informationStructure_standing_nonvacuous`,
  `Papers.arxiv_2411_11698.lemma_informationStructure_disproof`: full-infimum refutation under
  strictly positive standing source, nonnegative distortion, and strictly positive feasibility
  hypotheses (`main.tex:231-246`).

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{lemma:information-structure}`, `\eqref{NRDF-simplified}`, `\eqref{CondMI-3-letter}`:
  `exists_markovYChannel_strict_gap`, `lemma_informationStructure_standing_nonvacuous`,
  `lemma_informationStructure_disproof`.

## Formalization notes

In `\label{lemma:information-structure}` (`\eqref{NRDF-simplified}`–`\eqref{CondMI-3-letter}`),
the paper asserts equality between `\eqref{NRDF}` and
$\min_{\tilde{\mathcal{Q}}_{[0,n]}(D)} \sum_{t=0}^n I(X_t; Y_t \mid Y_{t-1})$ and omits the
$\frac{1}{n+1}$ factor. Because $Y^n$ need not be first-order Markov, strict gaps hold both at
channel level (`exists_markovYChannel_strict_gap`) and for the full infima under strictly positive
standing hypotheses (`lemma_informationStructure_standing_nonvacuous`,
`lemma_informationStructure_disproof`). See `Papers/arxiv_2411_11698/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

section InformationStructureDisproof

private lemma pmf_fintype_sum_eq_one' {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe

private lemma stageMutualInfoNats_eq_channelMutualInfoNat {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : DiscreteChannel α β) :
    stageMutualInfoNats p W = channelMutualInfoNat p W := by
  rw [stageMutualInfoNats_eq_sum, channelMutualInfoNat_def]

private lemma eq_rec_const {ι β : Type*} {a b : ι} (h : a = b) (x : β) :
    @Eq.rec ι a (fun _ _ ↦ β) x b h = x := by subst h; rfl

private def homBoolSource (K : DiscreteChannel Bool Bool) : MarkovSource 2 (fun _ ↦ Bool) where
  init := PMF.uniformFintype Bool; step _ := K

/-- Binary noiseless identity Markov source on horizon $n = 2$ with uniform initial distribution
$X_0 \sim \mathrm{Bernoulli}(1/2)$ and transitions $X_1 = X_0$, $X_2 = X_1$. -/
@[expose] def noiselessBinaryMarkovSourceTwo : MarkovSource 2 (fun _ ↦ Bool) :=
  { init := PMF.uniformFintype Bool, step := fun _ ↦ PMF.pure }

lemma noiselessBinaryMarkovSourceTwo_def :
    noiselessBinaryMarkovSourceTwo =
      { init := PMF.uniformFintype Bool, step := fun _ ↦ PMF.pure } := rfl

private lemma noiselessBinaryMarkovSourceTwo_eq_hom :
    noiselessBinaryMarkovSourceTwo = homBoolSource PMF.pure := rfl

/-- Binary reproduction-Markov test channel on horizon $n = 2$ with $Y_0 = X_0$,
$Y_1 \equiv \mathrm{false}$, and $Y_2 = X_2$. -/
@[expose] def noiselessSkipMiddleChannel :
    MarkovYChannelSeq 2 (fun _ ↦ Bool) (fun _ ↦ Bool) where
  init x := PMF.pure x
  step t _ x := Fin.cases (PMF.pure false) (fun _ ↦ PMF.pure x) t

lemma noiselessSkipMiddleChannel_def :
    noiselessSkipMiddleChannel =
      { init := fun x ↦ PMF.pure x
        step := fun t _ x ↦ Fin.cases (PMF.pure false) (fun _ ↦ PMF.pure x) t } := rfl

private abbrev pt0 (b : Bool) : PrefixTuple (fun _ : Fin 3 ↦ Bool) 0 := b

private lemma stageMutualInfoNats_pure_eq_log_two :
    stageMutualInfoNats (PMF.uniformFintype Bool) (PMF.pure : DiscreteChannel Bool Bool) =
      Real.log 2 := by
  rw [stageMutualInfoNats_eq_sum, channelOutputPMF_def, PMF.bind_pure]
  simp only [Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    PMF.pure_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one,
    ENNReal.toReal_zero, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, mul_zero,
    zero_div, Real.log_zero, add_zero, zero_add]
  norm_num; ring

private lemma stageMutualInfoNats_const_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (b₀ : β) : stageMutualInfoNats p (fun _ : α ↦ PMF.pure b₀) = 0 := by
  classical
  have hout : channelOutputPMF p (fun _ : α ↦ PMF.pure b₀) = PMF.pure b₀ := by
    ext b; simp [channelOutputPMF_def, PMF.bind_const]
  rw [stageMutualInfoNats_eq_sum, hout]
  exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
    by_cases hy : y = b₀ <;> simp [hy, PMF.pure_apply]

private lemma jpref0_hom (K : DiscreteChannel Bool Bool) (x0 y0 : Bool) :
    jointPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 0 (pt0 x0, pt0 y0) =
      if x0 = y0 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [jointPrefixPMF_zero]
  change channelJointPMF (homBoolSource K).init noiselessSkipMiddleChannel.toCausal.init
    (x0, y0) = _
  rw [channelJointPMF_apply]
  simp [homBoolSource, noiselessSkipMiddleChannel, PMF.pure_apply]
  cases x0 <;> cases y0 <;> simp

private lemma jpref1_hom (K : DiscreteChannel Bool Bool) (x0 x1 y0 y1 : Bool) :
    jointPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
        (PrefixTuple.cons (pt0 x0) x1, PrefixTuple.cons (pt0 y0) y1) =
      if x0 = y0 ∧ y1 = false then (2 : ℝ≥0∞)⁻¹ * K x0 x1 else 0 := by
  refine (jointPrefixPMF_succ_apply (homBoolSource K) noiselessSkipMiddleChannel.toCausal 0
    (pt0 x0) x1 (pt0 y0) y1).trans ?_
  have hs0 : (homBoolSource K).stepAt 0 (pt0 x0).last x1 = K x0 x1 := rfl
  have hq0 : noiselessSkipMiddleChannel.toCausal.stepAt 0 (pt0 y0) x1 y1 = PMF.pure false y1 :=
    rfl
  rw [jpref0_hom, hs0, hq0, PMF.pure_apply]; cases x0 <;> cases y0 <;> cases y1 <;> simp

private lemma jpref2_hom (K : DiscreteChannel Bool Bool) (x0 x1 x2 y0 y1 y2 : Bool) :
    jointPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 2
        (PrefixTuple.cons (PrefixTuple.cons (pt0 x0) x1) x2,
         PrefixTuple.cons (PrefixTuple.cons (pt0 y0) y1) y2) =
      if x0 = y0 ∧ y1 = false ∧ x2 = y2 then (2 : ℝ≥0∞)⁻¹ * K x0 x1 * K x1 x2 else 0 := by
  refine (jointPrefixPMF_succ_apply (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
    (PrefixTuple.cons (pt0 x0) x1) x2 (PrefixTuple.cons (pt0 y0) y1) y2).trans ?_
  have hs1 : (homBoolSource K).stepAt 1 (PrefixTuple.cons (pt0 x0) x1).last x2 = K x1 x2 := rfl
  have hq1 : noiselessSkipMiddleChannel.toCausal.stepAt 1
      (PrefixTuple.cons (pt0 y0) y1) x2 y2 = PMF.pure x2 y2 := rfl
  rw [jpref1_hom, hs1, hq1, PMF.pure_apply]
  cases x0 <;> cases y0 <;> cases y1 <;> cases x2 <;> cases y2 <;> simp [mul_assoc]

private lemma sum_pt1 {α : Type*} [AddCommMonoid α]
    (f : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1 → α) :
    ∑ x : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1, f x =
      ∑ x0 : Bool, ∑ x1 : Bool, f (PrefixTuple.cons (pt0 x0) x1) := Fintype.sum_prod_type _

private lemma stagePair1_hom (K : DiscreteChannel Bool Bool)
    (hcol : ∀ x1 : Bool, K true x1 + K false x1 = 1) (x y1 : Bool) :
    stagePairPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1 (x, y1) =
      if y1 = false then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [stagePairPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hsum : (∑ a0 : Bool, ∑ a1 : Bool, ∑ b0 : Bool, ∑ b1 : Bool,
      if a1 = x ∧ b1 = y1 then
        jointPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
          (PrefixTuple.cons (pt0 a0) a1, PrefixTuple.cons (pt0 b0) b1)
      else 0) = if y1 = false then (2 : ℝ≥0∞)⁻¹ else 0 := by
    simp_rw [jpref1_hom]; cases y1 <;> cases x <;> simp [← mul_add, hcol]
  rw [← hsum]; change (∑ a : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1,
    ∑ b : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1, _) = _
  rw [sum_pt1]; refine Finset.sum_congr rfl fun a0 _ ↦ Finset.sum_congr rfl fun a1 _ ↦ ?_
  rw [sum_pt1]; refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦ ?_
  refine ite_congr (propext ⟨fun h ↦ ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩,
    fun h ↦ Prod.ext h.1.symm h.2.symm⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma histY1_hom (K : DiscreteChannel Bool Bool) (y0 y1 : Bool) :
    historyYPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
        (PrefixTuple.cons (pt0 y0) y1) = if y1 = false then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [historyYPrefixPMF_apply_eq_sum]
  change (∑ x : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1,
    jointPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
      (x, PrefixTuple.cons (pt0 y0) y1)) = _
  rw [sum_pt1]; simp_rw [jpref1_hom]
  have hrow : K y0 true + K y0 false = 1 := by
    simpa [Fintype.sum_bool] using pmf_fintype_sum_eq_one' (K y0)
  cases y0 <;> cases y1 <;> simp [← mul_add, hrow]

private lemma histCondInput1_hom (K : DiscreteChannel Bool Bool) (y0 : Bool) :
    historyCondInputPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
        (PrefixTuple.cons (pt0 y0) false) = (K y0).bind K := by
  have hne : historyYPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
      (PrefixTuple.cons (pt0 y0) false) ≠ 0 := by rw [histY1_hom]; norm_num
  ext x2
  rw [historyCondInputPMF_apply_of_ne_zero _ _ 1 hne, histY1_hom, PMF.bind_apply, tsum_fintype]
  change (∑ x : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1,
    (jointPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
      (x, PrefixTuple.cons (pt0 y0) false) / (2 : ℝ≥0∞)⁻¹) * K x.last x2) = _
  rw [sum_pt1]
  have hterm (x0 x1 : Bool) :
      (jointPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1
        (PrefixTuple.cons (pt0 x0) x1, PrefixTuple.cons (pt0 y0) false) / (2 : ℝ≥0∞)⁻¹) *
        K (PrefixTuple.cons (pt0 x0) x1).last x2 =
      if x0 = y0 then K x0 x1 * K x1 x2 else 0 := by
    rw [show (PrefixTuple.cons (pt0 x0) x1).last = x1 from rfl, jpref1_hom]
    by_cases hx : x0 = y0
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hx, rfl⟩)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), mul_comm (2⁻¹ : ℝ≥0∞), mul_div_assoc,
        ENNReal.div_self (by norm_num) (by norm_num), mul_one]
    · simp [hx]
  simp_rw [hterm, Fintype.sum_bool]; cases y0 <;> simp

private lemma condMI0_hom (K : DiscreteChannel Bool Bool) :
    condMutualInfoHistory (homBoolSource K) noiselessSkipMiddleChannel.toCausal 0 = Real.log 2 :=
  stageMutualInfoNats_pure_eq_log_two

private lemma condMI1_hom (K : DiscreteChannel Bool Bool) :
    condMutualInfoHistory (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1 = 0 := by
  change condMutualInfoHistory (homBoolSource K) noiselessSkipMiddleChannel.toCausal
    (0 : Fin 2).succ = 0
  rw [condMutualInfoHistory_succ]
  exact Finset.sum_eq_zero fun yPrev _ ↦ by
    have hs : noiselessSkipMiddleChannel.toCausal.step 0 yPrev = fun _ ↦ PMF.pure false := rfl
    rw [hs, stageMutualInfoNats_const_eq_zero, mul_zero]

private lemma condMI2_hom (K : DiscreteChannel Bool Bool) :
    condMutualInfoHistory (homBoolSource K) noiselessSkipMiddleChannel.toCausal 2 =
      2⁻¹ * (stageMutualInfoNats ((K true).bind K) PMF.pure +
        stageMutualInfoNats ((K false).bind K) PMF.pure) := by
  change condMutualInfoHistory (homBoolSource K) noiselessSkipMiddleChannel.toCausal
    (1 : Fin 2).succ = _
  rw [condMutualInfoHistory_succ]
  change (∑ yPrev : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1,
    (historyYPrefixPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1 yPrev).toReal *
      stageMutualInfoNats
        (historyCondInputPMF (homBoolSource K) noiselessSkipMiddleChannel.toCausal 1 yPrev)
        (PMF.pure : DiscreteChannel Bool Bool)) = _
  rw [sum_pt1]
  simp only [Fintype.sum_bool, histY1_hom, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero,
    zero_mul, zero_add, histCondInput1_hom]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

private lemma directedInfo_noiseless_eq_log_two :
    directedInfo noiselessBinaryMarkovSourceTwo noiselessSkipMiddleChannel.toCausal =
      Real.log 2 := by
  rw [noiselessBinaryMarkovSourceTwo_eq_hom, directedInfo_def, Fin.sum_univ_three,
    condMI0_hom, condMI1_hom, condMI2_hom]
  have h0 (b : Bool) : stageMutualInfoNats ((PMF.pure b).bind PMF.pure)
      (PMF.pure : DiscreteChannel Bool Bool) = 0 := by
    rw [PMF.pure_bind, stageMutualInfoNats_def, channelMutualInfo_pure, mul_zero]
  rw [h0 true, h0 false]; ring

private lemma stageYMarginal_noiseless_one (y1 : Bool) :
    stageYMarginalPMF noiselessBinaryMarkovSourceTwo noiselessSkipMiddleChannel.toCausal 1 y1 =
      if y1 = false then 1 else 0 := by
  have hcol (x1 : Bool) :
      (PMF.pure : DiscreteChannel Bool Bool) true x1 + PMF.pure false x1 = 1 := by
    cases x1 <;> simp [PMF.pure_apply]
  rw [noiselessBinaryMarkovSourceTwo_eq_hom, stageYMarginalPMF_apply_eq_sum, Fintype.sum_bool,
    stagePair1_hom PMF.pure hcol, stagePair1_hom PMF.pure hcol]
  cases y1 <;> simp [← two_mul, ENNReal.mul_inv_cancel]

private lemma threeLetterCondPair_noiseless_one_false :
    threeLetterCondPairPMF noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal 1 false =
    channelJointPMF (PMF.uniformFintype Bool) (PMF.pure : DiscreteChannel Bool Bool) := by
  have h1 : stageYMarginalPMF noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal (1 : Fin 2).castSucc false = 1 := by
    simpa using stageYMarginal_noiseless_one false
  have hy1 : stageYMarginalPMF noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal (1 : Fin 2).castSucc false ≠ 0 := by rw [h1]; simp
  ext ⟨x2, y2⟩
  rw [threeLetterCondPairPMF_apply_of_ne_zero _ _ 1 hy1 x2 y2,
    channelJointPMF_apply (PMF.uniformFintype Bool) (PMF.pure : DiscreteChannel Bool Bool) x2 y2,
    h1, div_one, noiselessBinaryMarkovSourceTwo_eq_hom, Fintype.sum_prod_type]
  have hx2 (f : PrefixTuple (fun _ : Fin 3 ↦ Bool) 2 → ℝ≥0∞) :
      (∑ x, f x) = ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
        f (PrefixTuple.cons (PrefixTuple.cons (pt0 a0) a1) a2) := by
    change (∑ p : PrefixTuple (fun _ : Fin 3 ↦ Bool) 1 × Bool, f (PrefixTuple.cons p.1 p.2)) = _
    rw [Fintype.sum_prod_type, sum_pt1]
  have hsum : (∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool, ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
      if b1 = false ∧ a2 = x2 ∧ b2 = y2 then
        jointPrefixPMF (homBoolSource PMF.pure) noiselessSkipMiddleChannel.toCausal 2
          (PrefixTuple.cons (PrefixTuple.cons (pt0 a0) a1) a2,
           PrefixTuple.cons (PrefixTuple.cons (pt0 b0) b1) b2) else 0) =
      PMF.uniformFintype Bool x2 * PMF.pure x2 y2 := by
    have hterm (a0 a1 a2 b0 b1 b2 : Bool) :
        (if b1 = false ∧ a2 = x2 ∧ b2 = y2 then
          jointPrefixPMF (homBoolSource PMF.pure) noiselessSkipMiddleChannel.toCausal 2
            (PrefixTuple.cons (PrefixTuple.cons (pt0 a0) a1) a2,
             PrefixTuple.cons (PrefixTuple.cons (pt0 b0) b1) b2) else 0) =
        if b1 = false ∧ a2 = x2 ∧ b2 = y2 ∧ a0 = b0 ∧ a0 = a1 ∧ a1 = a2 ∧ a2 = b2 then
          (2 : ℝ≥0∞)⁻¹ else 0 := by
      rw [jpref2_hom, PMF.pure_apply, PMF.pure_apply]
      by_cases h1 : b1 = false ∧ a2 = x2 ∧ b2 = y2
      · by_cases h2 : a0 = b0 ∧ a0 = a1 ∧ a1 = a2 ∧ a2 = b2
        · rcases h1 with ⟨hb1, ha2, hb2⟩; rcases h2 with ⟨h0b, h01, h12, h2b⟩
          subst hb1 ha2 hb2 h01 h12; simp [h0b]
        · have hR : (if b1 = false ∧ a2 = x2 ∧ b2 = y2 ∧ a0 = b0 ∧ a0 = a1 ∧ a1 = a2 ∧ a2 = b2
              then (2 : ℝ≥0∞)⁻¹ else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h.2.2.2)
          rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1), hR]
          split_ifs with ha hb hc
          · exact False.elim (h2 ⟨ha.1, hb.symm, hc.symm, ha.2.2⟩)
          all_goals simp
      · rw [ite_eq_right_iff.mpr fun hn ↦ False.elim (h1 hn),
          ite_eq_right_iff.mpr fun hn ↦ False.elim (h1 ⟨hn.1, hn.2.1, hn.2.2.1⟩)]
    simp_rw [hterm]; cases x2 <;> cases y2 <;> simp [PMF.pure_apply]
  rw [← hsum]; change (∑ x : PrefixTuple (fun _ : Fin 3 ↦ Bool) 2,
    ∑ y : PrefixTuple (fun _ : Fin 3 ↦ Bool) 2, _) = _
  rw [hx2]; simp_rw [hx2]
  iterate 6 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [PrefixTuple.init_cons, PrefixTuple.last_cons, PrefixTuple.last_cons, PrefixTuple.last_cons]

private lemma threeLetterDirectedInfo_noiseless_eq_two_mul_log_two :
    threeLetterDirectedInfo noiselessBinaryMarkovSourceTwo noiselessSkipMiddleChannel.toCausal =
      2 * Real.log 2 := by
  rw [threeLetterDirectedInfo_def, Fin.sum_univ_three]
  have h0 : condMutualInfoThreeLetter noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal 0 = Real.log 2 := stageMutualInfoNats_pure_eq_log_two
  have h1 : condMutualInfoThreeLetter noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal 1 = 0 :=
    (condMutualInfoHistory_eq_threeLetter_one noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal).symm.trans (condMI1_hom PMF.pure)
  have h2 : condMutualInfoThreeLetter noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal 2 = Real.log 2 := by
    change condMutualInfoThreeLetter noiselessBinaryMarkovSourceTwo
      noiselessSkipMiddleChannel.toCausal (1 : Fin 2).succ = Real.log 2
    rw [condMutualInfoThreeLetter_succ, Fintype.sum_bool]
    have hmi : (let _ : MeasurableSpace Bool := ⊤
        (mutualInfo (threeLetterCondPairPMF noiselessBinaryMarkovSourceTwo
          noiselessSkipMiddleChannel.toCausal 1 false).toMeasure).toReal) = Real.log 2 := by
      dsimp only
      let _ : MeasurableSpace Bool := ⊤; have _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
      rw [threeLetterCondPair_noiseless_one_false,
        toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
        channelMutualInfoNat_def, ← stageMutualInfoNats_eq_sum]
      exact stageMutualInfoNats_pure_eq_log_two
    change (stageYMarginalPMF noiselessBinaryMarkovSourceTwo
        noiselessSkipMiddleChannel.toCausal 1 true).toReal * _ +
      (stageYMarginalPMF noiselessBinaryMarkovSourceTwo
        noiselessSkipMiddleChannel.toCausal 1 false).toReal * _ = Real.log 2
    simp [stageYMarginal_noiseless_one, hmi]
  rw [h0, h1, h2]; ring

/-- Counterexample on a binary Markov source ($n = 2$,
$\mathcal{X}_t = \mathcal{Y}_t = \mathrm{Bool}$) demonstrating that $I(X^n \to Y^n)$ and
$\sum_{t=0}^n I(X_t; Y_t \mid Y_{t-1})$ can differ strictly even for a reproduction-Markov test
channel $\{P_t(y_t \mid y_{t-1}, x_t)\}$ (`\label{lemma:information-structure}`,
`\eqref{CondMI-3-letter}`). -/
theorem exists_markovYChannel_strict_gap :
    ∃ (src : MarkovSource 2 (fun _ ↦ Bool))
      (M : MarkovYChannelSeq 2 (fun _ ↦ Bool) (fun _ ↦ Bool)),
      directedInfo src M.toCausal < threeLetterDirectedInfo src M.toCausal := by
  refine ⟨noiselessBinaryMarkovSourceTwo, noiselessSkipMiddleChannel, ?_⟩
  rw [directedInfo_noiseless_eq_log_two, threeLetterDirectedInfo_noiseless_eq_two_mul_log_two]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Strictly positive binary symmetric Markov source on horizon $n = 2$ with uniform initial law
$X_0 \sim \mathrm{Bernoulli}(1/2)$ and BSC$(1/10000)$ transitions $X_{t+1} \mid X_t$. -/
@[expose] def strictGapSource : MarkovSource 2 (fun _ ↦ Bool) :=
  { init := PMF.uniformFintype Bool
    step := fun _ ↦ binarySymmetricChannel (1 / 10000) (by norm_num) (by norm_num) }

lemma strictGapSource_def :
    strictGapSource =
      { init := PMF.uniformFintype Bool
        step := fun _ ↦ binarySymmetricChannel (1 / 10000) (by norm_num) (by norm_num) } := rfl

private lemma strictGapSource_eq_hom :
    strictGapSource =
      homBoolSource (binarySymmetricChannel (1 / 10000) (by norm_num) (by norm_num)) := rfl

/-- Single-letter nonnegative distortion family on horizon $n = 2$: Hamming distortion at stages
$t \in \{0, 2\}$ and indicator distortion $\mathbf{1}\{y_1 = \mathrm{true}\}$ at $t = 1$. -/
@[expose] def strictGapDistortion : DistortionFamily 2 (fun _ ↦ Bool) (fun _ ↦ Bool) :=
  Fin.cases (hammingDistortion Bool)
    (Fin.cases (fun _ y ↦ if y then 1 else 0) (fun _ ↦ hammingDistortion Bool))

lemma strictGapDistortion_def :
    strictGapDistortion =
      Fin.cases (hammingDistortion Bool)
        (Fin.cases (fun _ y ↦ if y then 1 else 0) (fun _ ↦ hammingDistortion Bool)) := rfl

private lemma strictGapDistortion_zero (x y : Bool) :
    strictGapDistortion 0 x y = hammingDistortion Bool x y := rfl

private lemma strictGapDistortion_one (x y : Bool) :
    strictGapDistortion 1 x y = if y then 1 else 0 := rfl

private lemma strictGapDistortion_two (x y : Bool) :
    strictGapDistortion 2 x y = hammingDistortion Bool x y := rfl

/-- Strictly positive per-stage distortion threshold vector $D_t = 1/10000$ for $t \in \{0,1,2\}$.
-/
@[expose] def strictGapThreshold : Fin 3 → ℝ := fun _ ↦ 1 / 10000

lemma strictGapThreshold_def : strictGapThreshold = fun _ : Fin 3 ↦ (1 : ℝ) / 10000 := rfl

private lemma channelOutputPMF_uniform_bsc (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelOutputPMF (PMF.uniformFintype Bool) (binarySymmetricChannel ε hε0 hε1) =
      PMF.uniformFintype Bool := by
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top y)
    ((PMF.uniformFintype Bool).apply_ne_top y), toReal_channelOutputPMF_apply]
  simp_rw [toReal_binarySymmetricChannel_apply]; cases y <;> simp <;> ring

private lemma map_rec_eq {ι : Type*} {A : ι → Type*} {a b : ι} (h : a = b)
    {α : Type*} (p : PMF α) (f : α → A a) :
    p.map (fun x ↦ h ▸ f x) = h ▸ (p.map f) := by subst h; rfl

private lemma markovSource_prefixPMF_succ {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] (src : MarkovSource n X) (k : ℕ) :
    src.prefixPMF (k + 1) =
      channelJointPMF (src.prefixPMF k) (fun xPrev ↦ src.stepAt k xPrev.last) := rfl

private lemma markovSource_marginalPMF_eq {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] (src : MarkovSource n X) (t : Fin (n + 1)) :
    src.marginalPMF t = (stageFin_val_of_lt t) ▸ (src.prefixPMF t.1).map PrefixTuple.last := rfl

private lemma map_fst_jointPrefixPMF {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    ∀ k : ℕ, (jointPrefixPMF src Q k).map Prod.fst = src.prefixPMF k
  | 0 => by rw [jointPrefixPMF_zero, MarkovSource.prefixPMF_zero]; exact map_fst_channelJointPMF _ _
  | k + 1 => by
    rw [jointPrefixPMF, markovSource_prefixPMF_succ, channelJointPMF_def, PMF.map_bind,
      ← map_fst_jointPrefixPMF src Q k, PMF.bind_map]
    congr 1; funext xyPrev; rw [PMF.map_comp]
    change (causalTransitionStep src Q k xyPrev).map ((PrefixTuple.cons xyPrev.1) ∘ Prod.fst) =
      (src.stepAt k xyPrev.1.last).map (PrefixTuple.cons xyPrev.1)
    rw [← PMF.map_comp, causalTransitionStep, map_fst_channelJointPMF]

private lemma map_fst_stagePairPMF {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin (n + 1)) :
    (stagePairPMF src Q t).map Prod.fst = src.marginalPMF t := by
  rw [stagePairPMF_def, markovSource_marginalPMF_eq, PMF.map_comp]
  change ((jointPrefixPMF src Q t.1).map
    ((fun x : PrefixTuple X t.1 ↦ (stageFin_val_of_lt t) ▸ x.last) ∘ Prod.fst)) = _
  rw [← PMF.map_comp, map_fst_jointPrefixPMF, map_rec_eq]

private lemma strictGapSource_marginalPMF_two :
    strictGapSource.marginalPMF 2 = PMF.uniformFintype Bool := by
  let bsc := binarySymmetricChannel (1 / 10000) (by norm_num) (by norm_num)
  have hstep : ∀ k : ℕ, k < 3 →
      (strictGapSource.prefixPMF k).map PrefixTuple.last = PMF.uniformFintype Bool := by
    intro k hk; induction k with
    | zero => exact PMF.map_id _
    | succ k ih =>
      have hk2 : k < 2 := by omega
      have hlast : (strictGapSource.prefixPMF (k + 1)).map PrefixTuple.last =
          (strictGapSource.prefixPMF k).bind (fun xP ↦ strictGapSource.stepAt k xP.last) := by
        rw [markovSource_prefixPMF_succ]
        exact (map_snd_channelJointPMF _ _).trans (channelOutputPMF_def _ _)
      have hsat (x : Bool) : strictGapSource.stepAt k x = bsc x := by
        rw [MarkovSource.stepAt_of_lt _ hk2]
        change (@Eq.rec (Fin 3) _ (fun _ _ ↦ DiscreteChannel Bool Bool) (@Eq.rec (Fin 3) _
          (fun _ _ ↦ DiscreteChannel Bool Bool) (strictGapSource.step ⟨k, hk2⟩) _ _) _ _) x = _
        rw [eq_rec_const, eq_rec_const]; rfl
      simp_rw [hlast, hsat]
      have hbind : (strictGapSource.prefixPMF k).bind (fun xP ↦ bsc xP.last) =
          channelOutputPMF ((strictGapSource.prefixPMF k).map PrefixTuple.last) bsc := by
        rw [channelOutputPMF_def, PMF.bind_map]; rfl
      rw [hbind, ih (by omega), channelOutputPMF_uniform_bsc]
  rw [markovSource_marginalPMF_eq]; dsimp only; exact hstep 2 (by norm_num)

private lemma noiselessSkipMiddle_mem_strictGap_markovY :
    noiselessSkipMiddleChannel ∈
      markovYDistortionSet strictGapSource strictGapDistortion strictGapThreshold := by
  set bsc := binarySymmetricChannel (1 / 10000) (by norm_num) (by norm_num)
  have hbsc_col (x1 : Bool) : bsc true x1 + bsc false x1 = 1 := by
    cases x1 <;> simp only [bsc, binarySymmetricChannel_apply, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  intro t; fin_cases t
  · change stageDistortion strictGapSource noiselessSkipMiddleChannel.toCausal
      strictGapDistortion 0 ≤ strictGapThreshold 0
    rw [stageDistortion_def, stagePairPMF_zero, Fintype.sum_prod_type]
    simp [strictGapDistortion_zero, hammingDistortion_def, strictGapThreshold,
      strictGapSource_def, noiselessSkipMiddleChannel_def, PMF.pure_apply]
  · change stageDistortion strictGapSource noiselessSkipMiddleChannel.toCausal
      strictGapDistortion 1 ≤ strictGapThreshold 1
    rw [strictGapSource_eq_hom, stageDistortion_def, Fintype.sum_prod_type]
    change ∑ x : Bool, ∑ y : Bool, (stagePairPMF (homBoolSource bsc)
      noiselessSkipMiddleChannel.toCausal 1 (x, y)).toReal * strictGapDistortion 1 x y ≤ _
    simp_rw [stagePair1_hom bsc hbsc_col, strictGapDistortion_one]
    norm_num [Fintype.sum_bool, strictGapThreshold]
  · change stageDistortion strictGapSource noiselessSkipMiddleChannel.toCausal
      strictGapDistortion 2 ≤ strictGapThreshold 2
    rw [strictGapSource_eq_hom, stageDistortion_def, Fintype.sum_prod_type]
    have hp2_off (x y : Bool) (hxy : x ≠ y) : stagePairPMF (homBoolSource bsc)
        noiselessSkipMiddleChannel.toCausal 2 (x, y) = 0 := by
      rw [stagePairPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rcases a with ⟨⟨a0', a1⟩, a2⟩; rcases b with ⟨⟨b0', b1⟩, b2⟩
      let a0 : Bool := a0'; let b0 : Bool := b0'
      split_ifs with h
      · have h1 := (Prod.mk.inj h).1.symm; have h2 := (Prod.mk.inj h).2.symm; dsimp only at h1 h2
        have hne : ¬(a0 = b0 ∧ b1 = false ∧ a2 = b2) := fun hc ↦ hxy (h1 ▸ h2 ▸ hc.2.2)
        change jointPrefixPMF (homBoolSource bsc) noiselessSkipMiddleChannel.toCausal 2
          (PrefixTuple.cons (PrefixTuple.cons (pt0 a0) a1) a2,
           PrefixTuple.cons (PrefixTuple.cons (pt0 b0) b1) b2) = 0
        rw [jpref2_hom]; simp [hne]
      · rfl
    change ∑ x : Bool, ∑ y : Bool, (stagePairPMF (homBoolSource bsc)
      noiselessSkipMiddleChannel.toCausal 2 (x, y)).toReal * strictGapDistortion 2 x y ≤ _
    simp [strictGapDistortion_two, hammingDistortion_def, hp2_off true false (by decide),
      hp2_off false true (by decide), strictGapThreshold]

/-- All standing positivity, nonnegativity, and nonempty-feasibility hypotheses for
`\label{lemma:information-structure}` hold jointly on
`(strictGapSource, strictGapDistortion, strictGapThreshold)`. -/
theorem lemma_informationStructure_standing_nonvacuous :
    (∀ x₀ : Bool, 0 < strictGapSource.init x₀) ∧
    (∀ (t : Fin 2) (xPrev xNext : Bool), 0 < strictGapSource.step t xPrev xNext) ∧
    (∀ (t : Fin 3) (x y : Bool), 0 ≤ strictGapDistortion t x y) ∧
    (∀ t : Fin 3, 0 < strictGapThreshold t) ∧
    (causalDistortionSet strictGapSource strictGapDistortion strictGapThreshold).Nonempty ∧
    (markovYDistortionSet strictGapSource strictGapDistortion strictGapThreshold).Nonempty := by
  refine ⟨fun _ ↦ by simp [strictGapSource], fun t xPrev xNext ↦ ?_, fun t x y ↦ ?_,
    fun _ ↦ by norm_num [strictGapThreshold], ⟨noiselessSkipMiddleChannel.toCausal,
      markovYDistortionSet_image_subset_causalDistortionSet _ _ _
        ⟨noiselessSkipMiddleChannel, noiselessSkipMiddle_mem_strictGap_markovY, rfl⟩⟩,
    ⟨noiselessSkipMiddleChannel, noiselessSkipMiddle_mem_strictGap_markovY⟩⟩
  · simp only [strictGapSource, binarySymmetricChannel_apply, ENNReal.ofReal_pos]
    split_ifs <;> norm_num
  · fin_cases t <;> first | exact hammingDistortion_nonneg Bool x y |
      (change 0 ≤ strictGapDistortion 1 x y; rw [strictGapDistortion_one]
       split_ifs <;> norm_num)

private lemma binEntropy_lt_of_le_one_div_4000 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 4000) :
    Real.binEntropy p < 1 / 100 := by
  have hle : Real.binEntropy p ≤ Real.binEntropy (1 / 4000) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp1.trans (by norm_num)⟩
      ⟨by norm_num, by norm_num⟩ hp1
  have h2 : Real.negMulLog (1 - 1 / 4000) ≤ 1 / 4000 := by
    linarith [Real.negMulLog_le_one_sub_self (show (0 : ℝ) ≤ 1 - 1 / 4000 by norm_num)]
  have hlog : Real.log 4000 ≤ 12 * Real.log 2 :=
    (Real.log_le_log (by norm_num) (show (4000 : ℝ) ≤ 2 ^ 12 by norm_num)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have h1 : Real.negMulLog (1 / 4000) = (1 / 4000 : ℝ) * Real.log 4000 := by
    rw [Real.negMulLog_def]; dsimp only
    rw [show (1 / 4000 : ℝ) = (4000 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (1 / 4000), h1] at hle
  linarith [Real.log_two_lt_d9]

private lemma directedInfo_strictGap_noiseless_lt :
    directedInfo strictGapSource noiselessSkipMiddleChannel.toCausal < 0.72 := by
  let ε : ℝ := 1 / 10000; let pErr : ℝ := 2 * ε * (1 - ε)
  have hpErr0 : 0 ≤ pErr := by norm_num [pErr, ε]
  have hpErr1 : pErr ≤ 1 := by norm_num [pErr, ε]
  let bsc := binarySymmetricChannel ε (by norm_num [ε]) (by norm_num [ε])
  have hsq (b : Bool) : (bsc b).bind bsc = binarySymmetricChannel pErr hpErr0 hpErr1 b := by
    ext x2; rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> cases x2 <;> simp only [bsc, binarySymmetricChannel_apply, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    · rw [← ENNReal.ofReal_mul (by norm_num [ε]), ← ENNReal.ofReal_mul (by norm_num [ε]),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; simp [pErr, ε]; ring
  have hmi_bsc (b : Bool) :
      stageMutualInfoNats (binarySymmetricChannel pErr hpErr0 hpErr1 b) PMF.pure =
        Real.binEntropy pErr := by
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [stageMutualInfoNats_eq_channelMutualInfoNat,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, channelOutputPMF_def, PMF.bind_pure]
    simp [pmfShannonEntropyReal_pure, pmfShannonEntropyReal_binarySymmetricChannel_apply,
      Real.qaryEntropyBase_def, Real.qaryEntropy_two, mul_div_cancel₀ _ hlog2]
  rw [strictGapSource_eq_hom, directedInfo_def, Fin.sum_univ_three,
    condMI0_hom, condMI1_hom, condMI2_hom]
  change Real.log 2 + 0 + 2⁻¹ * (stageMutualInfoNats ((bsc true).bind bsc) PMF.pure +
    stageMutualInfoNats ((bsc false).bind bsc) PMF.pure) < 0.72
  rw [hsq true, hsq false, hmi_bsc true, hmi_bsc false]
  have hbin := binEntropy_lt_of_le_one_div_4000 hpErr0 (by norm_num [pErr, ε])
  linarith [Real.log_two_lt_d9]

private lemma stageYMarginal_mul_threeLetter_sum_le
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) (yLast : Y t.castSucc) (hy : stageYMarginalPMF src Q t.castSucc yLast ≠ 0)
    (f : X t.succ → Y t.succ → ℝ≥0∞) :
    stageYMarginalPMF src Q t.castSucc yLast *
        ∑ xy : X t.succ × Y t.succ, threeLetterCondPairPMF src Q t yLast xy * f xy.1 xy.2 ≤
      ∑ xy : X t.succ × Y t.succ, stagePairPMF src Q t.succ xy * f xy.1 xy.2 := by
  classical
  let S := stageYMarginalPMF src Q t.castSucc yLast
  have hS_top : S ≠ ∞ := (stageYMarginalPMF src Q t.castSucc).apply_ne_top yLast
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
  rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hmul : S * threeLetterCondPairPMF src Q t yLast (x, y) =
      ∑ z : PrefixTuple X (t.1 + 1) × PrefixTuple Y (t.1 + 1),
        let _ := Classical.propDecidable ((stageFin_castSucc t) ▸ z.2.init.last = yLast ∧
          (stageFin_succ t) ▸ z.1.last = x ∧ (stageFin_succ t) ▸ z.2.last = y)
        if (stageFin_castSucc t) ▸ z.2.init.last = yLast ∧
            (stageFin_succ t) ▸ z.1.last = x ∧ (stageFin_succ t) ▸ z.2.last = y then
          jointPrefixPMF src Q (t.1 + 1) z else 0 := by
    rw [threeLetterCondPairPMF_apply_of_ne_zero _ _ t hy x y]
    exact ENNReal.mul_div_cancel' (fun h ↦ False.elim (hy h)) (fun h ↦ False.elim (hS_top h))
  rw [hmul, stagePairPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs with h1 h2 h2 <;>
    first | rfl | exact zero_le | exact False.elim (h2 (Prod.ext h1.2.1.symm h1.2.2.symm))

private lemma pmfShannonEntropyReal_ge_neg_log_of_le {α : Type*} [Fintype α]
    (r : PMF α) {M : ℝ} (_hM : 0 < M) (hr : ∀ a : α, (r a).toReal ≤ M) :
    -Real.log M ≤ pmfShannonEntropyReal r := by
  rw [pmfShannonEntropyReal_def, ← one_mul (-Real.log M), ← PMF.sum_toReal_eq_one r,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := r a)) with h0 | hpos
  · simp [← h0]
  · rw [Real.negMulLog_def]; have hlog := Real.log_le_log hpos (hr a); nlinarith

private lemma bool_condEntropy_lt_of_ne_prob (q : PMF (Bool × Bool))
    (hle : q.toMeasure.real {z : Bool × Bool | z.2 ≠ z.1} ≤ 1 / 4000) :
    condEntropyRVReal Prod.fst Prod.snd q.toMeasure < 1 / 100 :=
  (condEntropyRVReal_le_binEntropy_of_card_two (X := Bool) (Y := Bool) (U := Prod.fst)
    (V := Prod.snd) (P := q.toMeasure) (by simp) measurable_fst.aemeasurable
    measurable_snd.aemeasurable (gHat := id) measurable_id).trans_lt
    (binEntropy_lt_of_le_one_div_4000 measureReal_nonneg hle)

private lemma bool_ne_measureReal_eq_sum_hamming (q : PMF (Bool × Bool)) :
    q.toMeasure.real {z : Bool × Bool | z.2 ≠ z.1} =
      ∑ p : Bool × Bool, (q p).toReal * hammingDistortion Bool p.1 p.2 := by
  rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun p _ ↦
    ne_of_lt ((Set.indicator_le_self _ _ p).trans_lt (q.apply_ne_top p).lt_top)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.2 ≠ p.1 <;> [simp [hp, hp.symm]; simp [(not_ne_iff.mp hp).symm]]

private lemma pmf_mul_ite_ne_top {α : Type*} (p : PMF α) (P : α → Prop)
    [DecidablePred P] (a : α) : p a * (if P a then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
  split_ifs <;> simp [p.apply_ne_top a]

private lemma sum_pmf_mul_ite_fst (p : PMF (Bool × Bool)) (x2 : Bool) :
    (∑ xy : Bool × Bool, p xy * if xy.1 = x2 then (1 : ℝ≥0∞) else 0) = (p.map Prod.fst) x2 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun xy _ ↦ by by_cases h : xy.1 = x2 <;> simp [h, Ne.symm]

private lemma sum_toReal_pmf_mul_ite_ne (p : PMF (Bool × Bool)) :
    (∑ z : Bool × Bool, (p z * if z.2 ≠ z.1 then (1 : ℝ≥0∞) else 0).toReal) =
      ∑ z : Bool × Bool, (p z).toReal * hammingDistortion Bool z.1 z.2 :=
  Finset.sum_congr rfl fun z _ ↦ by
    by_cases h : z.2 ≠ z.1 <;> [simp [h, h.symm]; simp [(not_ne_iff.mp h).symm]]

private lemma threeLetterDirectedInfo_strictGap_ge
    (Q : CausalChannelSeq 2 (fun _ ↦ Bool) (fun _ ↦ Bool))
    (hQ : Q ∈ causalDistortionSet strictGapSource strictGapDistortion strictGapThreshold) :
    1.28 ≤ threeLetterDirectedInfo strictGapSource Q := by
  rw [threeLetterDirectedInfo_def, Fin.sum_univ_three]
  have h0 : Real.log 2 - 1 / 100 ≤ condMutualInfoThreeLetter strictGapSource Q 0 := by
    change Real.log 2 - 1 / 100 ≤ stageMutualInfoNats strictGapSource.init Q.init
    let P₀ : Measure (Bool × Bool) := (channelJointPMF strictGapSource.init Q.init).toMeasure
    have hmi_eq : stageMutualInfoNats strictGapSource.init Q.init =
        (mutualInfoRV Prod.fst Prod.snd P₀).toReal := by
      have hmap : P₀.map (fun z : Bool × Bool ↦ (z.1, z.2)) = P₀ := Measure.map_id
      rw [mutualInfoRV_def, hmap, toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
        stageMutualInfoNats_eq_channelMutualInfoNat]
    have hfst : shannonEntropyRVReal Prod.fst P₀ = Real.log 2 := by
      rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ measurable_fst,
        map_fst_channelJointPMF, shannonEntropyReal_toMeasure]
      simpa [strictGapSource, Fintype.card_bool] using
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
    have hcond_lt := bool_condEntropy_lt_of_ne_prob _ (le_trans (by
      rw [bool_ne_measureReal_eq_sum_hamming, stageDistortion_def, stagePairPMF_zero]
      exact Finset.sum_le_sum fun p _ ↦ by rw [strictGapDistortion_zero])
      ((hQ 0).trans (by norm_num [strictGapThreshold])))
    rw [hmi_eq, toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hfst]; linarith
  have h1 : 0 ≤ condMutualInfoThreeLetter strictGapSource Q 1 := by
    change 0 ≤ condMutualInfoThreeLetter strictGapSource Q (0 : Fin 2).succ
    rw [condMutualInfoThreeLetter_succ]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h2 : (9999 / 10000 : ℝ) * (Real.log 2 - 1 / 9999 - 1 / 100) ≤
      condMutualInfoThreeLetter strictGapSource Q 2 := by
    have hpTrue_eq : (stageYMarginalPMF strictGapSource Q 1 true).toReal =
        stageDistortion strictGapSource Q strictGapDistortion 1 := by
      rw [stageDistortion_def, Fintype.sum_prod_type, stageYMarginalPMF_apply_eq_sum,
        Fintype.sum_bool, ENNReal.toReal_add ((stagePairPMF strictGapSource Q 1).apply_ne_top _)
          ((stagePairPMF strictGapSource Q 1).apply_ne_top _)]
      simp_rw [strictGapDistortion_one]; simp
    have hpSum : (stageYMarginalPMF strictGapSource Q 1 true).toReal +
        (stageYMarginalPMF strictGapSource Q 1 false).toReal = 1 := by
      simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (stageYMarginalPMF strictGapSource Q 1)
    have hpFalse_ge : (9999 / 10000 : ℝ) ≤
        (stageYMarginalPMF strictGapSource Q 1 false).toReal := by
      have hpTrue_le : (stageYMarginalPMF strictGapSource Q 1 true).toReal ≤ 1 / 10000 :=
        hpTrue_eq ▸ hQ 1
      linarith
    have hyFalse : stageYMarginalPMF strictGapSource Q (1 : Fin 2).castSucc false ≠ 0 := by
      intro h0; have h0r := congrArg ENNReal.toReal h0
      change (stageYMarginalPMF strictGapSource Q 1 false).toReal = 0 at h0r; linarith
    let q := threeLetterCondPairPMF strictGapSource Q 1 false
    let μ := q.toMeasure; let P2 := stagePairPMF strictGapSource Q 2
    have hq_fst_le (x2 : Bool) : ((q.map Prod.fst) x2).toReal ≤ 5000 / 9999 := by
      have hle := stageYMarginal_mul_threeLetter_sum_le strictGapSource Q 1 false hyFalse
        (fun x _ ↦ if x = x2 then 1 else 0)
      change stageYMarginalPMF strictGapSource Q (1 : Fin 2).castSucc false *
          (∑ xy : Bool × Bool, q xy * if xy.1 = x2 then (1 : ℝ≥0∞) else 0) ≤
        ∑ xy : Bool × Bool, P2 xy * if xy.1 = x2 then (1 : ℝ≥0∞) else 0 at hle
      rw [sum_pmf_mul_ite_fst, sum_pmf_mul_ite_fst, map_fst_stagePairPMF strictGapSource Q 2,
        strictGapSource_marginalPMF_two, PMF.uniformFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat] at hle
      have hreal : (stageYMarginalPMF strictGapSource Q 1 false).toReal *
          ((q.map Prod.fst) x2).toReal ≤ 2⁻¹ := by
        simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (by norm_num) hle
      nlinarith
    have hent_fst : Real.log 2 - 1 / 9999 ≤ shannonEntropyRVReal Prod.fst μ := by
      rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ measurable_fst,
        shannonEntropyReal_toMeasure]
      have hge := pmfShannonEntropyReal_ge_neg_log_of_le (q.map Prod.fst) (by norm_num) hq_fst_le
      have hlog_inv : -Real.log (5000 / 9999 : ℝ) =
          Real.log 2 - Real.log (10000 / 9999 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          show (10000 : ℝ) = 2 * 5000 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
      have hlog_err := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10000 / 9999 by norm_num)
      linarith
    have herr_le : μ.real {z : Bool × Bool | z.2 ≠ z.1} ≤ 1 / 4000 := by
      have hle := stageYMarginal_mul_threeLetter_sum_le strictGapSource Q 1 false hyFalse
        (fun x y ↦ if y ≠ x then 1 else 0)
      have hreal := ENNReal.toReal_mono (ne_of_lt (ENNReal.sum_lt_top.mpr fun p _ ↦
        (pmf_mul_ite_ne_top P2 (fun z ↦ z.2 ≠ z.1) p).lt_top)) hle
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_sum (fun p _ ↦ pmf_mul_ite_ne_top q (fun z ↦ z.2 ≠ z.1) p),
        ENNReal.toReal_sum (fun p _ ↦ pmf_mul_ite_ne_top P2 (fun z ↦ z.2 ≠ z.1) p)] at hreal
      change (stageYMarginalPMF strictGapSource Q 1 false).toReal *
          (∑ p : Bool × Bool, (q p * if p.2 ≠ p.1 then (1 : ℝ≥0∞) else 0).toReal) ≤
        ∑ p : Bool × Bool, (P2 p * if p.2 ≠ p.1 then (1 : ℝ≥0∞) else 0).toReal at hreal
      rw [sum_toReal_pmf_mul_ite_ne q, sum_toReal_pmf_mul_ite_ne P2,
        ← bool_ne_measureReal_eq_sum_hamming q] at hreal
      have hdist2 : (∑ z : Bool × Bool, (P2 z).toReal * hammingDistortion Bool z.1 z.2) ≤
          1 / 10000 := hQ 2
      have hnn : 0 ≤ μ.real {z : Bool × Bool | z.2 ≠ z.1} := measureReal_nonneg
      nlinarith
    have hmi_ge : Real.log 2 - 1 / 9999 - 1 / 100 ≤ (mutualInfo μ).toReal := by
      have hmap : μ.map (fun z : Bool × Bool ↦ (z.1, z.2)) = μ := Measure.map_id
      rw [← hmap, ← mutualInfoRV_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        measurable_fst.aemeasurable measurable_snd.aemeasurable]
      linarith [bool_condEntropy_lt_of_ne_prob q herr_le]
    change _ ≤ condMutualInfoThreeLetter strictGapSource Q (1 : Fin 2).succ
    rw [condMutualInfoThreeLetter_succ, Fintype.sum_bool]
    have htrue_nn : 0 ≤ (stageYMarginalPMF strictGapSource Q 1 true).toReal *
        (let _ : MeasurableSpace Bool := ⊤
         (mutualInfo (threeLetterCondPairPMF strictGapSource Q 1 true).toMeasure).toReal) :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hfalse_ge := mul_le_mul hpFalse_ge hmi_ge (by linarith [Real.log_two_gt_d9])
      (by linarith)
    change _ ≤ (stageYMarginalPMF strictGapSource Q 1 true).toReal * _ +
      (stageYMarginalPMF strictGapSource Q 1 false).toReal * _
    linarith
  linarith [Real.log_two_gt_d9]

/-- Full-infimum disproof of Lemma 1 (`\label{lemma:information-structure}`,
`\eqref{NRDF-simplified}`–`\eqref{CondMI-3-letter}`) under all standing positivity and
nonemptiness hypotheses on `(strictGapSource, strictGapDistortion, strictGapThreshold)`:
both the normalized NRDF values and the raw infima over $\mathcal{Q}_{[0,2]}(D)$ and
$\tilde{\mathcal{Q}}_{[0,2]}(D)$ exhibit a strict gap. -/
theorem lemma_informationStructure_disproof :
    (nrdf strictGapSource strictGapDistortion strictGapThreshold <
      threeLetterNRDF strictGapSource strictGapDistortion strictGapThreshold) ∧
    (sInf ((fun Q ↦ directedInfo strictGapSource Q) ''
        causalDistortionSet strictGapSource strictGapDistortion strictGapThreshold) <
      sInf ((fun M : MarkovYChannelSeq 2 (fun _ ↦ Bool) (fun _ ↦ Bool) ↦
          threeLetterDirectedInfo strictGapSource M.toCausal) ''
        markovYDistortionSet strictGapSource strictGapDistortion strictGapThreshold)) ∧
    (nrdf strictGapSource strictGapDistortion strictGapThreshold <
      sInf ((fun M : MarkovYChannelSeq 2 (fun _ ↦ Bool) (fun _ ↦ Bool) ↦
          threeLetterDirectedInfo strictGapSource M.toCausal) ''
        markovYDistortionSet strictGapSource strictGapDistortion strictGapThreshold)) := by
  let S₁ := (fun Q ↦ directedInfo strictGapSource Q) ''
    causalDistortionSet strictGapSource strictGapDistortion strictGapThreshold
  let S₂ := (fun M : MarkovYChannelSeq 2 (fun _ ↦ Bool) (fun _ ↦ Bool) ↦
    threeLetterDirectedInfo strictGapSource M.toCausal) ''
    markovYDistortionSet strictGapSource strictGapDistortion strictGapThreshold
  have hbdd : BddBelow S₁ :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact directedInfo_nonneg strictGapSource Q⟩
  have hM_mem := noiselessSkipMiddle_mem_strictGap_markovY
  have hInf_lt : sInf S₁ < 0.72 :=
    (csInf_le hbdd ⟨noiselessSkipMiddleChannel.toCausal, hM_mem, rfl⟩).trans_lt
      directedInfo_strictGap_noiseless_lt
  have hne3 : S₂.Nonempty := ⟨_, noiselessSkipMiddleChannel, hM_mem, rfl⟩
  have hInf3_ge : 1.28 ≤ sInf S₂ :=
    le_csInf hne3 fun _ ⟨M, hM, hm⟩ ↦ hm ▸ threeLetterDirectedInfo_strictGap_ge M.toCausal hM
  rw [nrdf_def, threeLetterNRDF_def]
  change (1 / ((2 : ℝ) + 1)) * sInf S₁ < (1 / ((2 : ℝ) + 1)) * sInf S₂ ∧
    sInf S₁ < sInf S₂ ∧ (1 / ((2 : ℝ) + 1)) * sInf S₁ < sInf S₂
  refine ⟨by norm_num; linarith, by linarith, by norm_num; linarith⟩

end InformationStructureDisproof

end Papers.arxiv_2411_11698
