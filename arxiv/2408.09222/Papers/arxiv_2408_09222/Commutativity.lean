module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Ryota Kuroki, arXiv:2408.09222v1.
-/

public import Papers.arxiv_2408_09222.Main

/-! # The commutator application of Corollary 2.5 -/

namespace Papers.arxiv_2408_09222

public section

variable {A : Type*} [Ring A] {x : A}

/-- The finite intersection argument in the proof of Proposition 2.8.
The empty product generates the whole ring. -/
theorem nil_list_prod (l : List A) (h : ∀ c ∈ l, Nil {c} x) : Nil {l.prod} x := by
  induction l with
  | nil =>
    rw [List.prod_nil]
    simpa using (Nil.intro (Set.mem_singleton (1 : A))).left x
  | cons a l ih =>
    rw [List.prod_cons]
    simpa using nil_inter (U := ∅) (a := a) (b := l.prod) (x := x)
      (by simpa using h a List.mem_cons_self)
      (by simpa using ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc))

/-- Proposition 2.8. Products are ordered, and the central elements need not be distinct. -/
theorem commutator_mem_nil (x y : A) (cs : List A)
    (hc : ∀ c ∈ cs, ∀ z : A, c * z = z * c) :
    Nil {(cs.map fun c ↦ x - c).prod} (x * y - y * x) := by
  apply nil_list_prod
  intro d hd
  obtain ⟨c, h, rfl⟩ := List.mem_map.mp hd
  have ht := Nil.intro (Set.mem_singleton (x - c))
  have hm := (nilIdeal {x - c}).sub_mem
    (mem_nilIdeal.mpr (ht.right y)) (mem_nilIdeal.mpr (ht.left y))
  rw [sub_mul, mul_sub, hc c h y, sub_sub_sub_cancel_right] at hm
  exact mem_nilIdeal.mp hm

/-- In a reduced ring a tripotent element is central. -/
theorem tripotent_central [IsReduced A] (hx : x ^ 3 = x) (y : A) : x * y = y * x := by
  have h := commutator_mem_nil x y [0, 1, -1] (by
    intro c hc z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [zero_mul, mul_zero]
    · rw [one_mul, mul_one]
    · rw [neg_mul, mul_neg, one_mul, mul_one])
  have he : x * ((x - 1) * (x + 1)) = 0 := by
    rw [mul_add, sub_mul, one_mul, mul_one, sub_add_sub_cancel, mul_sub, mul_one,
      ← mul_assoc, ← pow_two, ← pow_succ, hx, sub_self]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sub_zero,
    sub_neg_eq_add, he] at h
  have hm := mem_nilIdeal.mpr h
  rw [reduced_iff_nil_zero.mp inferInstance, TwoSidedIdeal.mem_bot] at hm
  exact sub_eq_zero.mp hm

/-- The same centrality statement using the bundled center. -/
theorem tripotent_mem_center [IsReduced A] (hx : x ^ 3 = x) : x ∈ Subring.center A :=
  Subring.mem_center_iff.mpr fun y ↦ (tripotent_central hx y).symm

/-- The concluding application in Section 2. -/
theorem tripotent_commutative (h : ∀ r : A, r ^ 3 = r) (x y : A) : x * y = y * x := by
  have : IsReduced A := (reduced_iff_square A).mpr fun r hr ↦ by
    calc
      r = r ^ 3 := (h r).symm
      _ = 0 := by rw [pow_succ, hr, zero_mul]
  exact tripotent_central (h x) y

end

end Papers.arxiv_2408_09222
