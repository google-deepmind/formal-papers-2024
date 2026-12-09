module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PermanentIP
public import PaperLib.Computability.Quantum.CircuitEncoding
public import Papers.arxiv_2403_09994.Prerequisites.Computability.Quantum.ObliviousQMA
public import PaperLib.Computability.Quantum.ReversibleFunction

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Search Permanent Evaluation Subroutine (`EvalPerm`) and Sampling Inequalities

This helper module supports the unconditional proof of `PP ⊆ BQP/qpoly → PP ⊆ YQP*` in
`Papers.arxiv_2403_09994.PPInYQPStar`, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Quantitative Hilbert-space, sampling, and Cauchy–Schwarz helpers**:
   * `nonUnit_applySeq_sub_sq`: unnormalized sequential gentle-measurement lower bound
     `‖v‖ ^ 2 - 2 * ‖v‖ * ∑ ‖M v - v‖ ≤ ‖applySeq ops v‖ ^ 2`.
   * `card_mod_ge`, `card_mod_le`, `one_add_div_pow_le_two`: exact counting bounds for uniform
     sampling modulo `m` from `K` fair coins.
   * `ofCodes_map_relabelGate`: wire-embedding bridge `Circuit.ofCodes W₂ (gs.map (relabelGate f))
     = (Circuit.ofCodes W₁ gs).mapWires e`.
2. **MSB-to-LSB binary search and `EvalPerm` quantum subroutine**:
   * `msbPrefixVal`, `msbToNat`, `msbBinarySearch_exact`: exact recovery of any `V < 2 ^ bT` from
     `bT` sequential threshold queries `prefix + 2 ^ (bT - 1 - s) ≤ V`.
   * Given any `BQP/qpoly` verifier `(U, ψ)` for `fixedPermGELang` and polynomial-time unary
     parameters `(N, bP, bT, eAmp)`, builds a uniform quantum circuit family `evalPermCodes` that
     evaluates `NatPermanent A % p` cleanly on input register `(p, A)` using `QMAAmplify` on
     `ψ^{⊗ 12 eAmp}`, leaving `(p, A)` untouched on every basis input and succeeding on the honest
     product advice `ψ^{⊗ 12 eAmp}` with error at most `2 * bT * (2 ^ eAmp)⁻¹ / 2` (in fact
     `2 * bT * √((2 ^ eAmp)⁻¹)`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

/-! ### 1. Quantitative Hilbert-space, sampling, and wire-relabeling lemmas -/

/-- **Unnormalized sequential gentle-measurement bound**: for any list of contractions `ops` and
any vector `v` (not necessarily unit), `‖v‖ ^ 2 - 2 * ‖v‖ * ∑ ‖M v - v‖ ≤ ‖applySeq ops v‖ ^ 2`. -/
theorem nonUnit_applySeq_sub_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (ops : List (E →ₗ[ℂ] E)) (hcon : ∀ M ∈ ops, ∀ w, ‖M w‖ ≤ ‖w‖) (v : E) :
    ‖v‖ ^ 2 - 2 * ‖v‖ * (ops.map fun M ↦ ‖M v - v‖).sum ≤ ‖applySeq ops v‖ ^ 2 := by
  set d := ‖applySeq ops v - v‖
  have h1 : ‖v‖ - d ≤ ‖applySeq ops v‖ := by
    have htri : ‖v‖ ≤ ‖applySeq ops v‖ + d := by
      calc
        ‖v‖ = ‖applySeq ops v - (applySeq ops v - v)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖applySeq ops v‖ + d := norm_sub_le _ _
    linarith
  have h2 : ‖v‖ ^ 2 - 2 * ‖v‖ * d ≤ ‖applySeq ops v‖ ^ 2 := by
    by_cases hd : d ≤ ‖v‖
    · nlinarith [sq_nonneg d]
    · nlinarith [sq_nonneg ‖applySeq ops v‖, norm_nonneg v]
  have h3 : d ≤ (ops.map fun M ↦ ‖M v - v‖).sum := norm_applySeq_sub_le ops hcon v
  nlinarith [norm_nonneg v]

/-- Lower counting bound for uniform residues modulo `m` in `Fin K`. -/
theorem card_mod_ge {K m r : ℕ} (hm : 0 < m) (hr : r < m) :
    K / m ≤ ((univ : Finset (Fin K)).filter fun u : Fin K ↦ u.val % m = r).card := by
  let f : Fin (K / m) → Fin K := fun q ↦
    ⟨q.val * m + r, by
      have h1 : q.val + 1 ≤ K / m := q.2
      have h2 : (q.val + 1) * m ≤ (K / m) * m := Nat.mul_le_mul_right m h1
      have h3 : (K / m) * m ≤ K := Nat.div_mul_le_self K m
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    have hmul : a.val * m = b.val * m := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm hmul)
  have hsub : (univ : Finset (Fin (K / m))).image f ⊆
      (univ : Finset (Fin K)).filter fun u : Fin K ↦ u.val % m = r := by
    intro u hu
    obtain ⟨q, -, rfl⟩ := mem_image.mp hu
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    dsimp only [f]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  calc
    K / m = (univ : Finset (Fin (K / m))).card := by simp
    _ = ((univ : Finset (Fin (K / m))).image f).card :=
        (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ ((univ : Finset (Fin K)).filter fun u : Fin K ↦ u.val % m = r).card :=
        Finset.card_le_card hsub

/-- Upper counting bound for uniform residues modulo `m` in `Fin K`. -/
theorem card_mod_le {K m r : ℕ} :
    ((univ : Finset (Fin K)).filter fun u : Fin K ↦ u.val % m = r).card ≤ K / m + 1 := by
  let g : Fin K → Fin (K / m + 1) := fun u ↦
    ⟨u.val / m, Nat.lt_succ_of_le (Nat.div_le_div_right u.2.le)⟩
  let S := (univ : Finset (Fin K)).filter fun u : Fin K ↦ u.val % m = r
  have hginj : Set.InjOn g S := by
    intro a ha b hb hab
    rw [Finset.mem_coe, mem_filter] at ha hb
    have hdiv : a.val / m = b.val / m := congrArg Fin.val hab
    have h1 := Nat.div_add_mod a.val m
    have h2 := Nat.div_add_mod b.val m
    rw [hdiv] at h1
    exact Fin.ext (by linarith [ha.2, hb.2])
  calc
    S.card = (S.image g).card := (Finset.card_image_of_injOn hginj).symm
    _ ≤ (univ : Finset (Fin (K / m + 1))).card := Finset.card_le_card (subset_univ _)
    _ = K / m + 1 := by simp

/-- Elementary power upper bound `(1 + 1 / (4 * m)) ^ m ≤ 2` for every `1 ≤ m`. -/
theorem one_add_div_pow_le_two {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (4 * (m : ℝ))) ^ m ≤ 2 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have haux : ∀ k ≤ m, (1 + 1 / (4 * (m : ℝ))) ^ k ≤ 1 + (k : ℝ) / (2 * (m : ℝ)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
      have h1 := ih (by omega)
      have hbase : 0 ≤ 1 + 1 / (4 * (m : ℝ)) := by positivity
      calc
        (1 + 1 / (4 * (m : ℝ))) ^ (k + 1)
          = (1 + 1 / (4 * (m : ℝ))) ^ k * (1 + 1 / (4 * (m : ℝ))) := pow_succ _ _
        _ ≤ (1 + (k : ℝ) / (2 * (m : ℝ))) * (1 + 1 / (4 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 hbase
        _ = 1 + (k : ℝ) / (2 * (m : ℝ)) + 1 / (4 * (m : ℝ)) +
              (k : ℝ) / (8 * (m : ℝ) ^ 2) := by ring
        _ ≤ 1 + (k : ℝ) / (2 * (m : ℝ)) + 1 / (4 * (m : ℝ)) +
              (m : ℝ) / (8 * (m : ℝ) ^ 2) := by
            gcongr
        _ = 1 + ((k : ℝ) + 1) / (2 * (m : ℝ)) - 1 / (8 * (m : ℝ)) := by
            field_simp [hm_pos.ne']; ring
        _ ≤ 1 + ((k + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) := by
            push_cast; linarith [show (0 : ℝ) < 1 / (8 * (m : ℝ)) by positivity]
  have htop := haux m le_rfl
  have hdiv : (m : ℝ) / (2 * (m : ℝ)) = 1 / 2 := by field_simp [hm_pos.ne']
  linarith

/-- Cauchy–Schwarz bound for a finite sum of square roots. -/
theorem sum_sqrt_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, Real.sqrt (a i)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (a i))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)

/-- Weighted Cauchy–Schwarz bound for nonnegative weights `w`. -/
theorem weighted_sum_mul_sqrt_le {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, w i * a i * Real.sqrt (b i)) ^ 2 ≤
      (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i) * a i) (fun i ↦ Real.sqrt (w i) * Real.sqrt (b i))
  have hlhs :
      (∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * Real.sqrt (b i))) =
        ∑ i ∈ s, w i * a i * Real.sqrt (b i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc
      Real.sqrt (w i) * a i * (Real.sqrt (w i) * Real.sqrt (b i))
        = (Real.sqrt (w i) * Real.sqrt (w i)) * a i * Real.sqrt (b i) := by ring
      _ = w i * a i * Real.sqrt (b i) := by rw [Real.mul_self_sqrt (hw i hi)]
  have hr1 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * a i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hr2 : ∑ i ∈ s, (Real.sqrt (w i) * Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, w i * b i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi), Real.sq_sqrt (hb i hi)]
  rwa [hlhs, hr1, hr2] at h

/-! ### 2. MSB-to-LSB binary search arithmetic -/

/-- Value contributed by the first `s` MSB-ordered bits of `bits` at total bit-width `bT`. -/
def msbPrefixVal (s bT : ℕ) (bits : List Bool) : ℕ :=
  ((List.range s).map fun u ↦ if bits.getD u false then 2 ^ (bT - 1 - u) else 0).sum

/-- Natural number encoded in `bT` MSB-first bits. -/
def msbToNat (bT : ℕ) (bits : List Bool) : ℕ :=
  msbPrefixVal bT bT bits

theorem msbToNat_eq (bT : ℕ) (bits : List Bool) : msbToNat bT bits = msbPrefixVal bT bT bits := by
  rfl

/-- Exact `s`-th threshold bit of `V` at bit-width `bT` (MSB-first: bit `bT - 1 - s`). -/
def msbBit (bT V s : ℕ) : Bool :=
  V.testBit (bT - 1 - s)

theorem msbPrefixVal_zero (bT : ℕ) (bits : List Bool) : msbPrefixVal 0 bT bits = 0 := by
  simp [msbPrefixVal]

theorem msbPrefixVal_succ (s bT : ℕ) (bits : List Bool) :
    msbPrefixVal (s + 1) bT bits =
      msbPrefixVal s bT bits + if bits.getD s false then 2 ^ (bT - 1 - s) else 0 := by
  simp [msbPrefixVal, List.range_succ, List.map_append, List.sum_append]

theorem msbPrefixVal_congr {s bT : ℕ} {b₁ b₂ : List Bool}
    (h : ∀ u < s, b₁.getD u false = b₂.getD u false) :
    msbPrefixVal s bT b₁ = msbPrefixVal s bT b₂ := by
  unfold msbPrefixVal
  congr 1
  exact List.map_congr_left fun u hu ↦ by rw [h u (List.mem_range.mp hu)]

/-- **Exactness of MSB-to-LSB binary search**: if `V < 2 ^ bT` and every step `s < bT` records
`bits.getD s false = decide (msbPrefixVal s bT bits + 2 ^ (bT - 1 - s) ≤ V)`, then
`msbToNat bT bits = V`. -/
theorem msbBinarySearch_exact {bT V : ℕ} (hV : V < 2 ^ bT) {bits : List Bool}
    (hstep : ∀ s < bT,
      bits.getD s false = decide (msbPrefixVal s bT bits + 2 ^ (bT - 1 - s) ≤ V)) :
    msbToNat bT bits = V := by
  have hinv : ∀ s ≤ bT,
      msbPrefixVal s bT bits ≤ V ∧ V < msbPrefixVal s bT bits + 2 ^ (bT - s) := by
    intro s hs; induction s with
    | zero => simpa [msbPrefixVal] using hV
    | succ s ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      rw [msbPrefixVal_succ, hstep s (by omega)]
      have hpow : 2 ^ (bT - s) = 2 ^ (bT - 1 - s) + 2 ^ (bT - 1 - s) := by
        rw [show bT - s = (bT - 1 - s) + 1 by omega, pow_succ]; ring
      have hsub : bT - (s + 1) = bT - 1 - s := by omega
      rw [hsub]
      by_cases hle : msbPrefixVal s bT bits + 2 ^ (bT - 1 - s) ≤ V
      · simp only [decide_eq_true hle, ↓reduceIte]
        exact ⟨hle, by omega⟩
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ⟨hlo, by omega⟩
  have hfinal := hinv bT le_rfl
  simp only [Nat.sub_self, pow_zero] at hfinal
  unfold msbToNat
  omega

/-- The unique exact MSB-first bitstring of `V < 2 ^ bT` satisfies the binary-search recurrence. -/
def msbBits (bT V : ℕ) : List Bool :=
  (List.range bT).map fun s ↦ V.testBit (bT - 1 - s)

theorem length_msbBits (bT V : ℕ) : (msbBits bT V).length = bT := by
  simp [msbBits]

theorem msbBits_step {bT V : ℕ} (hV : V < 2 ^ bT) {s : ℕ} (hs : s < bT) :
    (msbBits bT V).getD s false =
      decide (msbPrefixVal s bT (msbBits bT V) + 2 ^ (bT - 1 - s) ≤ V) := by
  have hrem : ∀ k ≤ bT,
      V = msbPrefixVal k bT (msbBits bT V) + V % 2 ^ (bT - k) := by
    intro k hk; induction k with
    | zero =>
      simp only [msbPrefixVal, List.range_zero, List.map_nil, List.sum_nil, zero_add, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt hV).symm
    | succ k ih =>
      have hk_lt : k < bT := by omega
      rw [msbPrefixVal_succ]
      have hget : (msbBits bT V).getD k false = V.testBit (bT - 1 - k) := by
        simp [msbBits, List.getD_eq_getElem?_getD, hk_lt]
      rw [hget]
      have hdiv_mod :
          V % 2 ^ (bT - k) =
            (if V.testBit (bT - 1 - k) then 2 ^ (bT - 1 - k) else 0) + V % 2 ^ (bT - (k + 1)) := by
        set m := bT - 1 - k
        have h1 : bT - k = m + 1 := by omega
        have h2 : bT - (k + 1) = m := by omega
        rw [h1, h2, Nat.testBit_eq_decide_div_mod_eq]
        have hmod_split : V % 2 ^ (m + 1) = (V / 2 ^ m % 2) * 2 ^ m + V % 2 ^ m := by
          have hdiv := Nat.div_add_mod (V / 2 ^ m) 2
          have hVeq := Nat.div_add_mod V (2 ^ m)
          have hq : V / 2 ^ (m + 1) = V / 2 ^ m / 2 := by
            rw [pow_succ, Nat.div_div_eq_div_mul]
          have hVeq2 := Nat.div_add_mod V (2 ^ (m + 1))
          have hmul :
              2 ^ (m + 1) * (V / 2 ^ (m + 1)) + (V / 2 ^ m % 2) * 2 ^ m + V % 2 ^ m = V := by
            calc
              2 ^ (m + 1) * (V / 2 ^ (m + 1)) + (V / 2 ^ m % 2) * 2 ^ m + V % 2 ^ m
                = 2 ^ m * (2 * (V / 2 ^ m / 2) + V / 2 ^ m % 2) + V % 2 ^ m := by
                    rw [hq, pow_succ]; ring
              _ = 2 ^ m * (V / 2 ^ m) + V % 2 ^ m := by rw [hdiv]
              _ = V := hVeq
          omega
        rw [hmod_split]
        have h01 : V / 2 ^ m % 2 = 0 ∨ V / 2 ^ m % 2 = 1 := by omega
        rcases h01 with h0 | h1'
        · simp [h0]
        · simp [h1']
      have hprev := ih (by omega)
      omega
  have hget : (msbBits bT V).getD s false = V.testBit (bT - 1 - s) := by
    simp [msbBits, List.getD_eq_getElem?_getD, hs]
  rw [hget]
  have h1 := hrem s (by omega)
  have h2 := hrem (s + 1) (by omega)
  rw [msbPrefixVal_succ, hget] at h2
  have hmod_lt : V % 2 ^ (bT - (s + 1)) < 2 ^ (bT - 1 - s) := by
    rw [show bT - (s + 1) = bT - 1 - s by omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  cases hb : V.testBit (bT - 1 - s)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at h2 ⊢
    simp [show ¬ msbPrefixVal s bT (msbBits bT V) + 2 ^ (bT - 1 - s) ≤ V by omega]
  · simp only [hb, ↓reduceIte] at h2 ⊢
    simp [show msbPrefixVal s bT (msbBits bT V) + 2 ^ (bT - 1 - s) ≤ V by omega]

theorem msbToNat_msbBits {bT V : ℕ} (hV : V < 2 ^ bT) : msbToNat bT (msbBits bT V) = V :=
  msbBinarySearch_exact hV fun _ hs ↦ msbBits_step hV hs

/-- Polynomial-time computability of `msbPrefixVal`. -/
theorem computableInPolyTime_msbPrefixVal {γ : Type} {enc : γ ↪ List Bool}
    {s bT : γ → ℕ} {bits : γ → List Bool}
    (hs : ComputableInPolyTime s enc encUnary)
    (hbT : ComputableInPolyTime bT enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun c ↦ msbPrefixVal (s c) (bT c) (bits c)) enc encNat := by
  have hterm : ComputableInPolyTime
      (fun q : γ × ℕ ↦ if (bits q.1).getD q.2 false then 2 ^ (bT q.1 - 1 - q.2) else 0)
      (encPair enc encUnary) encNat := by
    have hcond : ComputableInPolyTime (fun q : γ × ℕ ↦ (bits q.1).getD q.2 false)
        (encPair enc encUnary) encBool := by fun_prop
    have hexp : ComputableInPolyTime (fun q : γ × ℕ ↦ bT q.1 - 1 - q.2)
        (encPair enc encUnary) encUnary := by fun_prop
    have hpow := ComputableInPolyTime.binary_two_pow.comp hexp
    exact hcond.ite' hpow (.const 0)
  have hlist : ComputableInPolyTime
      (fun c ↦ (List.range (s c)).map fun u ↦
        if (bits c).getD u false then 2 ^ (bT c - 1 - u) else 0)
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hs) hterm
  exact ComputableInPolyTime.binary_sum.comp hlist

/-! ### 3. Fixed-width `(p, A)` encoding and the `EvalPerm` quantum subroutine -/

/-- Decode a fixed-width `(p, A)` bitstring of length `bP + N * N * bP` into `(p, A)`. -/
def decModMat (N bP : ℕ) (bs : List Bool) : ℕ × List (List ℕ) :=
  let p := ofBits (bs.take bP)
  let body := bs.drop bP
  let A := (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      ofBits ((body.drop ((i * N + j) * bP)).take bP)
  (p, A)

/-- Encode `(p, A)` into a fixed-width bitstring of length `bP + N * N * bP`. -/
def encModMat (N bP : ℕ) (p : ℕ) (A : List (List ℕ)) : List Bool :=
  BitString.lowBits bP p ++
    (List.range N).flatMap fun i ↦
      (List.range N).flatMap fun j ↦
        BitString.lowBits bP ((A.getD i []).getD j 0)

theorem length_encModMat (N bP p : ℕ) (A : List (List ℕ)) :
    (encModMat N bP p A).length = bP + N * N * bP := by
  have hrow (i : ℕ) :
      ((List.range N).flatMap fun j ↦ BitString.lowBits bP ((A.getD i []).getD j 0)).length =
        N * bP := by
    have : ∀ m, ((List.range m).flatMap fun j ↦
        BitString.lowBits bP ((A.getD i []).getD j 0)).length = m * bP := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
          BitString.length_lowBits]; ring
    exact this N
  have hmat :
      ((List.range N).flatMap fun i ↦
        (List.range N).flatMap fun j ↦ BitString.lowBits bP ((A.getD i []).getD j 0)).length =
        N * N * bP := by
    have : ∀ m, ((List.range m).flatMap fun i ↦
        (List.range N).flatMap fun j ↦ BitString.lowBits bP ((A.getD i []).getD j 0)).length =
        m * (N * bP) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
          hrow m]; ring
    rw [this N, mul_assoc]
  simp only [encModMat, List.length_append, BitString.length_lowBits, hmat]

theorem decModMat_encModMat {N bP p : ℕ} {A : List (List ℕ)}
    (hp : p < 2 ^ bP) (hA_len : A.length = N)
    (hA_rows : ∀ i < N, (A.getD i []).length = N)
    (hA_lt : ∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < 2 ^ bP) :
    decModMat N bP (encModMat N bP p A) = (p, A) := by
  unfold decModMat encModMat
  rw [List.take_left' (BitString.length_lowBits bP p), ofBits_lowBits hp,
    List.drop_left' (BitString.length_lowBits bP p)]
  refine Prod.ext rfl ?_
  let rowBits (i : ℕ) := (List.range N).flatMap fun j ↦
    BitString.lowBits bP ((A.getD i []).getD j 0)
  let matBits := (List.range N).flatMap rowBits
  have hrow_len (i : ℕ) : (rowBits i).length = N * bP := by
    dsimp [rowBits]
    have : ∀ m, ((List.range m).flatMap fun j ↦
        BitString.lowBits bP ((A.getD i []).getD j 0)).length = m * bP := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
          BitString.length_lowBits]; ring
    exact this N
  have hslice (i j : ℕ) (hi : i < N) (hj : j < N) :
      (matBits.drop ((i * N + j) * bP)).take bP =
        BitString.lowBits bP ((A.getD i []).getD j 0) := by
    have hsplit_range (M idx : ℕ) (hidx : idx < M) :
        List.range M = List.range idx ++ [idx] ++
          (List.range (M - (idx + 1))).map (idx + 1 + ·) := by
      apply List.ext_getElem (by simp; omega)
      intro u hu1 hu2
      rw [List.getElem_range]
      by_cases h1 : u < idx
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases h2 : u = idx
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]; omega
    have hmat_split :
        matBits = ((List.range i).flatMap rowBits) ++ rowBits i ++
          (((List.range (N - (i + 1))).map (i + 1 + ·)).flatMap rowBits) := by
      dsimp [matBits]
      rw [hsplit_range N i hi, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hrow_split :
        rowBits i =
          ((List.range j).flatMap fun u ↦ BitString.lowBits bP ((A.getD i []).getD u 0)) ++
          BitString.lowBits bP ((A.getD i []).getD j 0) ++
          (((List.range (N - (j + 1))).map (j + 1 + ·)).flatMap fun u ↦
            BitString.lowBits bP ((A.getD i []).getD u 0)) := by
      dsimp [rowBits]
      rw [hsplit_range N j hj, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hpref_len :
        (((List.range i).flatMap rowBits) ++
          ((List.range j).flatMap fun u ↦ BitString.lowBits bP ((A.getD i []).getD u 0))).length =
          (i * N + j) * bP := by
      have h1 : ((List.range i).flatMap rowBits).length = i * (N * bP) := by
        clear * - hrow_len
        induction i with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
            hrow_len m]; ring
      have h2 : ((List.range j).flatMap fun u ↦
          BitString.lowBits bP ((A.getD i []).getD u 0)).length = j * bP := by
        clear * -
        induction j with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
            BitString.length_lowBits]; ring
      rw [List.length_append, h1, h2]; ring
    rw [hmat_split, hrow_split]
    simp only [List.append_assoc]
    rw [← List.append_assoc ((List.range i).flatMap rowBits)
        ((List.range j).flatMap fun u ↦ BitString.lowBits bP ((A.getD i []).getD u 0)),
      List.drop_left' hpref_len, List.take_left' (BitString.length_lowBits bP _)]
  apply List.ext_getElem (by simp [hA_len])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < N := by simpa only [List.length_map, List.length_range] using hi1
  have hri_len : A[i].length = N := by
    have := hA_rows i hi
    simpa [List.getD_eq_getElem?_getD, hA_len, hi] using this
  apply List.ext_getElem (by simp [hri_len])
  intro j hj1 hj2
  simp only [List.getElem_map, List.getElem_range]
  have hj : j < N := by simpa only [List.length_map, List.length_range] using hj1
  change ofBits ((matBits.drop ((i * N + j) * bP)).take bP) = A[i][j]
  rw [hslice i j hi hj, ofBits_lowBits (hA_lt i hi j hj)]
  simp [List.getD_eq_getElem?_getD, hA_len, hi, hri_len, hj]

theorem computableInPolyTime_decModMat {γ : Type} {enc : γ ↪ List Bool}
    {N bP : γ → ℕ} {bs : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hbs : ComputableInPolyTime bs enc encBits) :
    ComputableInPolyTime (fun c ↦ decModMat (N c) (bP c) (bs c))
      enc (encPair encNat encNatTable) := by
  have hp : ComputableInPolyTime (fun c ↦ ofBits ((bs c).take (bP c))) enc encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hbs hbP)
  have hbody : ComputableInPolyTime (fun c ↦ (bs c).drop (bP c)) enc encBits :=
    ComputableInPolyTime.bitsDropWithInput hbs hbP
  have hA : ComputableInPolyTime
      (fun c ↦ (List.range (N c)).map fun i ↦
        (List.range (N c)).map fun j ↦
          ofBits ((((bs c).drop (bP c)).drop ((i * N c + j) * bP c)).take (bP c)))
      enc encNatTable := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hN.comp (.fst enc encUnary))) ?_
    have hslice : ComputableInPolyTime
        (fun s : (γ × ℕ) × ℕ ↦
          (((bs s.1.1).drop (bP s.1.1)).drop ((s.1.2 * N s.1.1 + s.2) * bP s.1.1)).take (bP s.1.1))
        (encPair (encPair enc encUnary) encUnary) encBits := by
      have hc : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.1)
          (encPair (encPair enc encUnary) encUnary) enc :=
        (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst'
      have hbody' := hbody.comp hc
      have hN' := hN.comp hc
      have hbP' := hbP.comp hc
      fun_prop
    exact ComputableInPolyTime.bitsToNat.comp hslice
  exact hp.prod hA

theorem computableInPolyTime_encModMat {γ : Type} {enc : γ ↪ List Bool}
    {N bP p : γ → ℕ} {A : γ → List (List ℕ)}
    (hN : ComputableInPolyTime N enc encUnary)
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hA : ComputableInPolyTime A enc encNatTable) :
    ComputableInPolyTime (fun c ↦ encModMat (N c) (bP c) (p c) (A c)) enc encBits := by
  have hpbits : ComputableInPolyTime (fun c ↦ BitString.lowBits (bP c) (p c)) enc encBits :=
    ComputableInPolyTime.bitsLow hbP hp
  have hrow : ComputableInPolyTime
      (fun q : γ × ℕ ↦ (List.range (N q.1)).flatMap fun j ↦
        BitString.lowBits (bP q.1) (((A q.1).getD q.2 []).getD j 0))
      (encPair enc encUnary) encBits := by
    have hcell : ComputableInPolyTime
        (fun s : (γ × ℕ) × ℕ ↦
          BitString.lowBits (bP s.1.1) (((A s.1.1).getD s.1.2 []).getD s.2 0))
        (encPair (encPair enc encUnary) encUnary) encBits := by
      have hA' : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ A s.1.1)
          (encPair (encPair enc encUnary) encUnary) encNatTable :=
        hA.comp ((ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst')
      have hval : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ ((A s.1.1).getD s.1.2 []).getD s.2 0)
          (encPair (encPair enc encUnary) encUnary) encNat := by fun_prop
      have hbP' : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ bP s.1.1)
          (encPair (encPair enc encUnary) encUnary) encUnary :=
        hbP.comp ((ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst')
      exact ComputableInPolyTime.bitsLow hbP' hval
    exact ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hN.comp (.fst enc encUnary))) hcell
  have hmat : ComputableInPolyTime
      (fun c ↦ (List.range (N c)).flatMap fun i ↦
        (List.range (N c)).flatMap fun j ↦
          BitString.lowBits (bP c) (((A c).getD i []).getD j 0))
      enc encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hN) hrow
  unfold encModMat
  exact ComputableInPolyTime.bitsAppend hpbits hmat

end Papers.arxiv_2403_09994
