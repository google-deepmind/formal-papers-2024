/-
Copyright (c) 2026 Pietro Bogani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Papers.arxiv_2411_03854.CyclicPdWitness
import Papers.arxiv_2411_03854.CyclicPdT1

/-!
# Refutations of Problems 1.1 and 1.2

The statements are the exact declarations in Kiss, Londner, Matolcsi and Somlai,
*Functional tilings and the Coven–Meyerowitz tiling conditions*, arXiv:2411.03854, §1.2
(CC BY 4.0), as formalized at upstream commit
`8c34f76dd2f3b34eb1690de3e4c723a8941a48f1`. The proofs use the shared cyclic witness, checked
hour-10 Lean certificate, and PaperLib at commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86`.
The new Lean application was AI-generated with OpenAI Codex.
-/

namespace Papers.arxiv_2411_03854.CyclicPdCounterexample

theorem not_PdTilingImpliesProperTilingProblem :
    ¬ Papers.arxiv_2411_03854.PdTilingImpliesProperTilingProblem := by
  intro h
  obtain ⟨B, hB⟩ := h 1800 cyclicSet ⟨complement, pdWitness⟩
  exact cyclicSet_not_satisfiesT1 (hB.satisfiesT1_left)

theorem not_PdTilingCovenMeyerowitzProblem :
    ¬ Papers.arxiv_2411_03854.PdTilingCovenMeyerowitzProblem := by
  intro h
  exact cyclicSet_not_satisfiesT1 (h 1800 cyclicSet complement pdWitness).1

#print axioms not_PdTilingImpliesProperTilingProblem
#print axioms not_PdTilingCovenMeyerowitzProblem

end Papers.arxiv_2411_03854.CyclicPdCounterexample
