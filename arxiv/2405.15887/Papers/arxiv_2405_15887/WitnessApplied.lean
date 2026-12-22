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
Satisfiability witness for Thiyageswaran, McCormick & Brennan (arXiv:2405.15887v2): Assumption 3
(bounded first-order interactions) holds for the sequence of empty graphs on `Fin (n + 1)`,
where every closed neighborhood is the unit alone.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

namespace TMB.WitnessApplied

/-- The empty graph on `Fin (n + 1)`. -/
def emptyG (n : ℕ) : Graph (Fin (n + 1)) where
  N _ := ∅
  symm _ _ := by simp
  irrefl _ := by simp

/-- Assumption 3 for the empty graphs: every closed neighborhood has size `1`. -/
theorem boundedFirstOrder_model : BoundedFirstOrder (fun n => Fin (n + 1)) emptyG :=
  ⟨1, fun n i => by simp [Graph.cnbhd, emptyG]⟩

end TMB.WitnessApplied

end Papers.arxiv_2405_15887
