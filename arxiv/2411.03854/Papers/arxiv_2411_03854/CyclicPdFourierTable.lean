/-
Copyright (c) 2026 Pietro Bogani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Papers.arxiv_2411_03854.CyclicPdCertificate
import PaperLib.NumberTheory.Cyclotomic.RamanujanSum

/-!
# Integer Fourier table for the cyclic witness

The two problems were posed by Gergely Kiss, Itay Londner, Máté Matolcsi and Gábor Somlai,
*Functional tilings and the Coven–Meyerowitz tiling conditions*, arXiv:2411.03854, §1.2
(CC BY 4.0). The site and numerator certificates reuse the checked Lean work in
`WeakTiling.problem_4_2/hour10/WeakTiling.problem_4_2.lean`; the exact Ramanujan replay is
`WeakTiling.problem_4_2/hour10/structure_pd_replay.py`. This Fourier table adaptation was
AI-generated with OpenAI Codex and uses PaperLib at commit
`73c76b4ba5589d4214cc55baeacc7d3984d29c86`.
-/

namespace Papers.arxiv_2411_03854.CyclicPdCounterexample

/-- Exact integer Fourier numerator, indexed by a natural frequency. -/
def spectrumNumerator (k : ℕ) : ℤ :=
  ∑ d ∈ Nat.divisors 1800,
    (numerator d : ℤ) * PaperLib.Nat.ramanujanSum (1800 / d) k

/-- The value of `240 * dftReal 1800 complement` on each gcd stratum. -/
def spectrumTable : ℕ → ℕ
  | 0 => 7200
  | 1 => 300
  | 2 => 270
  | 3 => 300
  | 4 => 270
  | 8 => 270
  | 9 => 300
  | 10 => 240
  | 30 => 1200
  | 50 => 240
  | 60 => 1800
  | 90 => 1200
  | 120 => 1800
  | 900 => 7200
  | 1800 => 7200
  | _ => 0

private def spectrumBadRows : Finset ℕ :=
  (Nat.divisors 1800 ∪ {0}).filter fun g =>
    spectrumNumerator g ≠ spectrumTable g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem spectrumBadRows_empty : spectrumBadRows = ∅ := by
  decide +kernel

theorem spectrumNumerator_table (g : ℕ)
    (hg : g = 0 ∨ g ∈ Nat.divisors 1800) :
    spectrumNumerator g = spectrumTable g := by
  have hg' : g ∈ Nat.divisors 1800 ∪ {0} := by
    rcases hg with rfl | hg
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ hg
  by_contra hne
  have hbad : g ∈ spectrumBadRows := Finset.mem_filter.mpr ⟨hg', hne⟩
  rw [spectrumBadRows_empty] at hbad
  simp at hbad

#print axioms spectrumNumerator_table

theorem spectrumTable_nonnegative (g : ℕ) : 0 ≤ (spectrumTable g : ℝ) := by
  positivity

end Papers.arxiv_2411_03854.CyclicPdCounterexample
