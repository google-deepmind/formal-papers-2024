/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan

Derived from Causalean (https://github.com/Jiyuan-Tan/CausalSmith, commit
176974158fbbdd62b709ba138d9bdcd3140acad3), Copyright 2026 Jiyuan Tan, licensed under the
Apache License, Version 2.0. Modified by Jeffrey Arnold, 2026: moved into
`Papers.arxiv_2405_15887`, pruned to the declarations this formalization uses, and adapted
to the formal-papers source policy.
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

public import Papers.arxiv_2405_15887.Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Products of finite probability distributions

`prodDesign`: the product of a finite family of independent designs, whose probability mass function
is the product of the coordinate probabilities.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset

namespace Causalean
namespace Experimentation
namespace DesignBased

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

/-- For a finite, equality-comparable index set whose coordinate finite types are finite,
a family of coordinate-specific finite probability distributions defines the product design,
which randomizes all coordinates independently: the probability of an assignment vector is the
product of the probabilities assigned to its coordinate values by their respective designs. -/
def prodDesign (D : ∀ i, FiniteDesign (α i)) : FiniteDesign (∀ i, α i) where
  p w := ∏ i, (D i).p (w i)
  p_nonneg w := Finset.prod_nonneg (fun i _ => (D i).p_nonneg (w i))
  p_sum := by
    rw [show (∑ w : ∀ i, α i, ∏ i, (D i).p (w i)) = ∏ i, ∑ a : α i, (D i).p a from by
          rw [Finset.prod_univ_sum]; rw [Fintype.piFinset_univ]]
    simp only [FiniteDesign.p_sum, Finset.prod_const_one]

end DesignBased
end Experimentation
end Causalean

end Papers.arxiv_2405_15887
