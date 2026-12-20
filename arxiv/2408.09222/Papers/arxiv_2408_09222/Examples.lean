module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Ryota Kuroki, arXiv:2408.09222v1.
-/

import Papers.arxiv_2408_09222.Commutativity
import Papers.arxiv_2408_09222.Entailment
import Papers.arxiv_2408_09222.Representation
import Papers.arxiv_2408_09222.Semiprime
import Mathlib.Data.ZMod.Basic

/-! # Nontrivial instances of the hypotheses -/

namespace Papers.arxiv_2408_09222

public section

/- Two different generators and genuinely larger multiples in the same nonzero ring. -/
example :
    Nil (insert 2 (∅ : Set ℤ)) 4 ∧ Nil (insert 3 (∅ : Set ℤ)) 9 ∧
    Radical (insert 2 (∅ : Set ℤ)) 4 ∧ Radical (insert 3 (∅ : Set ℤ)) 9 ∧
    (4 : ℤ) * 9 ≠ 0 := by
  have h₂ : (4 : ℤ) = 2 * 2 := by decide
  have h₃ : (9 : ℤ) = 3 * 3 := by decide
  rw [h₂, h₃]
  exact ⟨Nil.left _ (.intro (Or.inl rfl)), Nil.left _ (.intro (Or.inl rfl)),
    Radical.left _ (.intro (Or.inl rfl)), Radical.left _ (.intro (Or.inl rfl)), by decide⟩

/- The element six lies in both principal closures. -/
example :
    Nil (insert 2 (∅ : Set ℤ)) 6 ∧ Nil (insert 3 (∅ : Set ℤ)) 6 ∧
    Radical (insert 2 (∅ : Set ℤ)) 6 ∧ Radical (insert 3 (∅ : Set ℤ)) 6 := by
  rw [show (6 : ℤ) = 2 * 3 by decide]
  exact ⟨Nil.right _ (.intro (Or.inl rfl)), Nil.left _ (.intro (Or.inl rfl)),
    Radical.right _ (.intro (Or.inl rfl)), Radical.left _ (.intro (Or.inl rfl))⟩

example : ReducedIdeal (⊥ : TwoSidedIdeal ℤ) ∧ IsReduced ℤ := by
  refine ⟨?_, inferInstance⟩
  intro x hx
  rw [TwoSidedIdeal.mem_bot] at hx ⊢
  exact eq_zero_of_pow_eq_zero hx

example : (∀ x : ZMod 3, x ^ 3 = x) ∧ (1 : ZMod 3) ≠ -1 := by decide

end

end Papers.arxiv_2408_09222
