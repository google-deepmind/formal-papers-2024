module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Ryota Kuroki, arXiv:2408.09222v1.
-/

public import Papers.arxiv_2408_09222.Main
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Order.Zorn

/-! # Completely prime separation and the subdirect representation (Remark 2.6) -/

namespace Papers.arxiv_2408_09222

public section

variable {A : Type*} [Ring A] {U : Set A} {x : A}

/-- Each derivation from a nonempty chain of reduced ideals already holds at one stage. -/
theorem nil_chain {C : Set (TwoSidedIdeal A)} (hne : C.Nonempty)
    (hc : IsChain (· ≤ ·) C) (hr : ∀ I ∈ C, ReducedIdeal I)
    (h : Nil {r | ∃ I ∈ C, r ∈ I} x) : ∃ I ∈ C, x ∈ I := by
  induction h with
  | intro hx => exact hx
  | zero =>
    obtain ⟨I, hI⟩ := hne
    exact ⟨I, hI, I.zero_mem⟩
  | add _ _ ih ij =>
    obtain ⟨I, hI, hi⟩ := ih
    obtain ⟨J, hJ, hj⟩ := ij
    obtain ⟨K, hK, hiK, hjK⟩ := hc.directedOn I hI J hJ
    exact ⟨K, hK, K.add_mem (hiK hi) (hjK hj)⟩
  | mult z w _ ih =>
    obtain ⟨I, hI, hi⟩ := ih
    exact ⟨I, hI, I.mul_mem_right _ w (I.mul_mem_left z _ hi)⟩
  | red _ ih =>
    obtain ⟨I, hI, hi⟩ := ih
    exact ⟨I, hI, hr I hI _ hi⟩

/-- A completely prime ideal separating an element from the reduced closure. -/
theorem exists_completelyPrime (hx : ¬ Nil U x) :
    ∃ P : TwoSidedIdeal A, P.IsCompletelyPrime ∧ U ⊆ P ∧ x ∉ P := by
  let S := {I : TwoSidedIdeal A | ReducedIdeal I ∧ x ∉ I}
  have hbound : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ I ∈ C, ∃ J ∈ S, ∀ K ∈ C, K ≤ J := by
    intro C hC hc I hI
    refine ⟨nilIdeal {r | ∃ K ∈ C, r ∈ K}, ⟨nilIdeal_reduced _, ?_⟩, ?_⟩
    · intro h
      obtain ⟨K, hK, hk⟩ := nil_chain ⟨I, hI⟩ hc (fun J hj ↦ (hC hj).1) (mem_nilIdeal.mp h)
      exact (hC hK).2 hk
    · exact fun K hK _ hk ↦ mem_nilIdeal.mpr (.intro ⟨K, hK, hk⟩)
  obtain ⟨P, hle, hp, hmax⟩ := zorn_le_nonempty₀ S hbound (nilIdeal U)
    ⟨nilIdeal_reduced _, fun h ↦ hx (mem_nilIdeal.mp h)⟩
  have hext (a : A) (ha : a ∉ P) : Nil (insert a (P : Set A)) x := by
    by_contra hn
    have hm : nilIdeal (insert a (P : Set A)) ∈ S :=
      ⟨nilIdeal_reduced _, fun h ↦ hn (mem_nilIdeal.mp h)⟩
    have hle' : P ≤ nilIdeal (insert a (P : Set A)) :=
      fun _ h ↦ mem_nilIdeal.mpr (.intro (Or.inr h))
    exact ha (hmax hm hle' (mem_nilIdeal.mpr (.intro (Set.mem_insert _ _))))
  refine ⟨P, ⟨?_, ?_⟩, (nilIdeal_le hp.1).mp hle, hp.2⟩
  · intro htop
    exact hp.2 (htop.symm ▸ TwoSidedIdeal.mem_top A)
  · intro a b hab
    by_cases ha : a ∈ P
    · exact Or.inl ha
    right
    by_contra hb
    exact hp.2 ((nil_inter (hext a ha) (hext b hb)).least hp.1
      (Set.insert_subset hab (Set.Subset.refl _)))

/-- Remark 2.6. The intersection runs over all completely prime ideals containing `U`. -/
theorem nilIdeal_eq_sInf (U : Set A) :
    nilIdeal U = sInf {P : TwoSidedIdeal A | P.IsCompletelyPrime ∧ U ⊆ P} := by
  apply le_antisymm
  · apply le_sInf
    rintro P ⟨hp, hu⟩
    refine (nilIdeal_le ?_).mpr hu
    intro a ha
    rw [pow_two] at ha
    exact (hp.mem_or_mem ha).elim id id
  · intro x hx
    apply mem_nilIdeal.mpr
    by_contra hn
    obtain ⟨P, hp, hu, hnot⟩ := exists_completelyPrime hn
    exact hnot (((TwoSidedIdeal.mem_sInf A).mp hx) P ⟨hp, hu⟩)

/-- The unital projection associated to a two-sided ideal. -/
def projection (P : TwoSidedIdeal A) : A →+* A ⧸ P where
  __ := TwoSidedIdeal.Quotient.mk P
  map_one' := by
    let f := TwoSidedIdeal.Quotient.mk P
    obtain ⟨x, hx⟩ := TwoSidedIdeal.Quotient.mk_surjective P 1
    change f 1 = 1
    calc
      f 1 = f 1 * f x := by rw [show f x = 1 from hx, mul_one]
      _ = 1 := by rw [← map_mul, one_mul]; exact hx

/-- The canonical homomorphism to a product of domains is injective and every coordinate
is surjective. The index type may be empty for the zero ring. -/
theorem subdirect_representation (A : Type*) [Ring A] [IsReduced A] :
    let D := {P : TwoSidedIdeal A // P.IsCompletelyPrime}
    let π := fun P : D ↦ projection P.val
    (∀ P : D, IsDomain (A ⧸ P.val)) ∧
      Function.Injective (RingHom.pi π) ∧ ∀ P : D, Function.Surjective (π P) := by
  intro D π
  refine ⟨fun P ↦ TwoSidedIdeal.isCompletelyPrime_iff_isDomain_quotient.mp P.property,
    ?_, fun P ↦ TwoSidedIdeal.Quotient.mk_surjective P.val⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply (TwoSidedIdeal.mem_bot A).mp
  rw [← reduced_iff_nil_zero.mp inferInstance, nilIdeal_eq_sInf]
  apply (TwoSidedIdeal.mem_sInf A).mpr
  rintro P ⟨hp, _⟩
  rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact congrFun hab (⟨P, hp⟩ : D)

end

end Papers.arxiv_2408_09222
