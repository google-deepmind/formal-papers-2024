/-
Copyright (c) 2026 Pietro Bogani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Papers.arxiv_2411_03854.CyclicPdConvolution

namespace Papers.arxiv_2411_03854.CyclicPdCounterexample

theorem complement_zero : complement 0 = 1 := by
  simp [complement, numeratorAtZero]

theorem complement_nonnegative (x : ZMod 1800) : 0 ≤ complement x := by
  simp only [complement]
  positivity

theorem pdWitness : IsPdTilingComplement 1800 cyclicSet complement := by
  exact ⟨complement_zero, complement_nonnegative, complement_fourier_nonnegative,
    complement_convolution⟩

end Papers.arxiv_2411_03854.CyclicPdCounterexample
