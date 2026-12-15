module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Ryota Kuroki, arXiv:2408.09222v1.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.Prime

/-! # The semiprime analogue (Section 3) -/

namespace Papers.arxiv_2408_09222

public section

variable {A : Type*} [Ring A] {U : Set A} {I : TwoSidedIdeal A} {a b x y : A}

/-- Definition 3.1. The ideal test in the paper is precisely semiprimality of the quotient. -/
theorem semiprimeIdeal_iff :
    (∀ x : A, (∀ z : A, x * z * x ∈ I) → x ∈ I) ↔ IsSemiprimeRing (A ⧸ I) :=
  TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.symm.trans
    TwoSidedIdeal.isSemiprime_iff_isSemiprimeRing_quotient

/-- Definition 3.2. The last constructor has one premise for each ring element. -/
inductive Radical (U : Set A) : A → Prop
  | intro {x : A} : x ∈ U → Radical U x
  | zero : Radical U 0
  | add {x y : A} : Radical U x → Radical U y → Radical U (x + y)
  | mult (z w : A) {x : A} : Radical U x → Radical U (z * x * w)
  | semiprime {x : A} : (∀ z : A, Radical U (x * z * x)) → Radical U x

theorem Radical.left (z : A) (hx : Radical U x) : Radical U (z * x) := by
  simpa using hx.mult z 1

theorem Radical.right (z : A) (hx : Radical U x) : Radical U (x * z) := by
  simpa using hx.mult 1 z

/-- The two-sided ideal presented by Definition 3.2. -/
def radicalIdeal (U : Set A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | Radical U x} Radical.zero (fun hx hy ↦ Radical.add hx hy)
    (fun hx ↦ by simpa using Radical.left (-1) hx)
    (fun hx ↦ Radical.left _ hx) (fun hx ↦ Radical.right _ hx)

theorem mem_radicalIdeal : x ∈ radicalIdeal U ↔ Radical U x :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem radicalIdeal_semiprime (U : Set A) : (radicalIdeal U).IsSemiprime :=
  TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mpr
    fun _ hx ↦ mem_radicalIdeal.mpr (.semiprime fun z ↦ mem_radicalIdeal.mp (hx z))

theorem Radical.least (hx : Radical U x) (hI : I.IsSemiprime) (hU : U ⊆ I) : x ∈ I := by
  induction hx with
  | intro h => exact hU h
  | zero => exact I.zero_mem
  | add _ _ ih ij => exact I.add_mem ih ij
  | mult z w _ ih => exact I.mul_mem_right _ w (I.mul_mem_left z _ ih)
  | semiprime _ ih => exact TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hI _ ih

theorem radicalIdeal_le (hI : I.IsSemiprime) : radicalIdeal U ≤ I ↔ U ⊆ I :=
  ⟨fun h _ hx ↦ h (mem_radicalIdeal.mpr (.intro hx)),
    fun h _ hx ↦ (mem_radicalIdeal.mp hx).least hI h⟩

theorem semiprime_iff_radical_zero : IsSemiprimeRing A ↔ radicalIdeal ({0} : Set A) = ⊥ := by
  rw [isSemiprimeRing_iff_isSemiprime_bot]
  constructor
  · intro h
    exact le_bot_iff.mp
      ((radicalIdeal_le h).mpr (Set.singleton_subset_iff.mpr (zero_mem _)))
  · intro he
    rw [← he]
    exact radicalIdeal_semiprime _

/-- All products with left factor `a` and right factor `b`. -/
def sandwich (a b : A) : Set A := Set.range fun z : A ↦ a * z * b

/-- Theorem 3.3, pointwise in the middle factor. -/
theorem radical_product (hx : Radical (insert a U) x) (hy : Radical (insert b U) y) :
    ∀ w : A, Radical (U ∪ sandwich a b) (x * w * y) := by
  induction hx with
  | @intro r hu =>
    rcases hu with h | hu
    · subst r
      induction hy with
      | intro hv =>
        rintro w
        rcases hv with rfl | hv
        · exact .intro (.inr ⟨w, rfl⟩)
        · exact Radical.left _ (.intro (.inl hv))
      | zero => intro w; rw [mul_zero]; exact .zero
      | add _ _ ih ij => intro w; rw [mul_add]; exact .add (ih w) (ij w)
      | mult z t _ ih =>
        intro w
        simpa only [mul_assoc] using (ih (w * z)).right t
      | semiprime _ ih =>
        intro w
        apply Radical.semiprime
        intro z
        simpa only [mul_assoc] using ih (z * a * w) w
    · exact fun w ↦ Radical.right _ (Radical.right w (.intro (.inl hu)))
  | zero => intro w; rw [zero_mul, zero_mul]; exact .zero
  | add _ _ ih ij => intro w; rw [add_mul, add_mul]; exact .add (ih w) (ij w)
  | mult z t _ ih =>
    intro w
    simpa only [mul_assoc] using (ih (t * w)).left z
  | semiprime _ ih =>
    intro w
    apply Radical.semiprime
    intro z
    simpa only [mul_assoc] using ih (w * y * z) w

/-- Corollary 3.4. -/
theorem radical_inter (hx : Radical (insert a U) x) (hy : Radical (insert b U) x) :
    Radical (U ∪ sandwich a b) x :=
  .semiprime (radical_product hx hy)

end

end Papers.arxiv_2408_09222
