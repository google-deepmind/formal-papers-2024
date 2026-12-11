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

public import Papers.arxiv_2406_10002.Definitions
public import Papers.arxiv_2406_10002.Separation
public import Papers.arxiv_2406_10002.Theorem

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Elementary Universal Approximation Theorem: Main Entry Point

Summary module for Chris Monico's *An elementary proof of a universal approximation theorem*
(`arXiv:2406.10002v2`). Re-exports the definitions, three separation lemmas, and main universal
approximation theorem, and provides a concrete non-vacuity witness on the unit cube `[0, 1]^2`
with the standard logistic sigmoid activation.
-/

namespace Papers.arxiv_2406_10002

public section

/-- Non-vacuity witness for `dense_nn4_CK` using the standard logistic sigmoid on the unit cube
`[0, 1]^2 ⊆ ℝ^2`. -/
example : Dense (nnSetInCK sigmoid (Set.Icc (0 : Fin 2 → ℝ) 1) 4) := by
  have : CompactSpace (Set.Icc (0 : Fin 2 → ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact dense_nn4_CK isSquashingFunction_sigmoid

end

end Papers.arxiv_2406_10002
