module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Ryota Kuroki, arXiv:2408.09222v1.
-/

public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Subring.Basic

/-! # Reduced ideals and the constructive product theorem (Section 2) -/

namespace Papers.arxiv_2408_09222

public section

variable {A : Type*} [Ring A] {U : Set A} {I : TwoSidedIdeal A} {a b x y : A}

/-- Definition 2.1, in the square-zero formulation of the paper. -/
theorem reduced_iff_square (A : Type*) [Ring A] :
    IsReduced A ↔ ∀ x : A, x ^ 2 = 0 → x = 0 := by
  refine ⟨fun _ _ h ↦ eq_zero_of_pow_eq_zero h, fun h ↦ ⟨?_⟩⟩
  rintro x ⟨n, hn⟩
  induction n with
  | zero => simpa using congrArg (x * ·) hn
  | succ n ih =>
    cases n with
    | zero => simpa using hn
    | succ n =>
      apply ih
      apply h
      rw [← pow_mul, show (n + 1) * 2 = (n + 1 + 1) + n by omega, pow_add _ (n + 1 + 1),
        hn, zero_mul]

/-- Membership tested by the canonical projection. -/
theorem quotient_zero (I : TwoSidedIdeal A) (x : A) :
    I.ringCon.mk' x = 0 ↔ x ∈ I :=
  I.ringCon.eq (a := x) (b := 0)

/-- The criterion for a reduced ideal, expressed without quotient representatives. -/
@[expose] def ReducedIdeal (I : TwoSidedIdeal A) : Prop :=
  ∀ x : A, x ^ 2 ∈ I → x ∈ I

/-- Definition 2.1 identifies this criterion with reducedness of the quotient. -/
theorem reducedIdeal_iff : ReducedIdeal I ↔ IsReduced I.ringCon.Quotient := by
  rw [reduced_iff_square]
  constructor
  · intro h q
    obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective q
    rw [← map_pow, quotient_zero, quotient_zero]
    exact h r
  · intro h r
    simpa only [← map_pow, quotient_zero] using h (I.ringCon.mk' r)

/-- Cyclic permutation of two blocks in a reduced ideal. -/
theorem ReducedIdeal.rotate (h : ReducedIdeal I) (hxy : x * y ∈ I) : y * x ∈ I := by
  apply h
  simpa only [pow_two, mul_assoc] using
    I.mul_mem_right _ x (I.mul_mem_left y _ hxy)

/-- An arbitrary factor can be inserted between two blocks. -/
theorem ReducedIdeal.insert_factor (h : ReducedIdeal I) (z : A) (hxy : x * y ∈ I) :
    x * z * y ∈ I := by
  exact h.rotate (by rw [← mul_assoc]; exact I.mul_mem_right _ z (h.rotate hxy))

/-- Lemma 2.2 for arbitrary lists. The extra right factor carries the prefix in the
induction on adjacent transpositions. -/
theorem ReducedIdeal.perm (h : ReducedIdeal I) {l r : List A} (p : l.Perm r)
    (hl : l.prod ∈ I) : r.prod ∈ I := by
  suffices ∀ z : A, l.prod * z ∈ I → r.prod * z ∈ I by simpa using this 1 (by simpa)
  clear hl
  induction p with
  | nil => exact fun _ hz ↦ hz
  | cons a p ih =>
    intro z hz
    rw [List.prod_cons, mul_assoc] at hz ⊢
    apply h.rotate
    rw [mul_assoc]
    apply ih
    rw [← mul_assoc]
    exact h.rotate hz
  | swap a b l =>
    intro z hz
    simp only [List.prod_cons, mul_assoc] at hz ⊢
    let t := l.prod * z
    have h₁ : b * t * (a * t) ∈ I := h.insert_factor t hz
    have h₂ : b * t * a * b * t ∈ I :=
      h.insert_factor b (by rw [mul_assoc]; exact h₁)
    apply h
    simpa only [pow_two, mul_assoc, t] using I.mul_mem_left a _ h₂
  | trans _ _ ih₁ ih₂ => exact fun z hz ↦ ih₂ z (ih₁ z hz)

/-- Lemma 2.2 with a permutation of the index set. -/
theorem permutation_lemma (h : ReducedIdeal I) {n : ℕ} (f : Fin n → A)
    (σ : Equiv.Perm (Fin n)) (hf : (List.ofFn f).prod ∈ I) :
    (List.ofFn (f ∘ σ)).prod ∈ I := by
  have hp : (List.finRange n).Perm ((List.finRange n).map σ) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
      ((List.nodup_finRange _).map σ.injective)).mpr
    intro i
    exact ⟨fun _ ↦ List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, σ.apply_symm_apply _⟩,
      fun _ ↦ List.mem_finRange _⟩
  rw [List.ofFn_eq_map] at hf ⊢
  simpa only [List.map_map] using h.perm (hp.map f) hf

/-- Definition 2.3. Evidence that an element belongs to the reduced closure of `U`. -/
inductive Nil (U : Set A) : A → Prop
  | intro {x : A} : x ∈ U → Nil U x
  | zero : Nil U 0
  | add {x y : A} : Nil U x → Nil U y → Nil U (x + y)
  | mult (z w : A) {x : A} : Nil U x → Nil U (z * x * w)
  | red {x : A} : Nil U (x ^ 2) → Nil U x

theorem Nil.left (z : A) (hx : Nil U x) : Nil U (z * x) := by
  simpa using hx.mult z 1

theorem Nil.right (z : A) (hx : Nil U x) : Nil U (x * z) := by
  simpa using hx.mult 1 z

/-- The two-sided ideal presented by the inductive family. -/
def nilIdeal (U : Set A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | Nil U x} Nil.zero (fun hx hy ↦ Nil.add hx hy)
    (fun hx ↦ by simpa using Nil.left (-1) hx)
    (fun hx ↦ Nil.left _ hx) (fun hx ↦ Nil.right _ hx)

theorem mem_nilIdeal : x ∈ nilIdeal U ↔ Nil U x :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem nilIdeal_reduced (U : Set A) : ReducedIdeal (nilIdeal U) :=
  fun _ hx ↦ mem_nilIdeal.mpr (.red (mem_nilIdeal.mp hx))

theorem Nil.least (hx : Nil U x) (hI : ReducedIdeal I) (hU : U ⊆ I) : x ∈ I := by
  induction hx with
  | intro h => exact hU h
  | zero => exact I.zero_mem
  | add _ _ ih ij => exact I.add_mem ih ij
  | mult z w _ ih => exact I.mul_mem_right _ w (I.mul_mem_left z _ ih)
  | red _ ih => exact hI _ ih

/-- Minimality, including containment of the generators. -/
theorem nilIdeal_le (hI : ReducedIdeal I) : nilIdeal U ≤ I ↔ U ⊆ I :=
  ⟨fun h _ hx ↦ h (mem_nilIdeal.mpr (.intro hx)),
    fun h _ hx ↦ (mem_nilIdeal.mp hx).least hI h⟩

theorem reduced_iff_nil_zero : IsReduced A ↔ nilIdeal ({0} : Set A) = ⊥ := by
  rw [reduced_iff_square]
  constructor
  · intro h
    have hb : ReducedIdeal (⊥ : TwoSidedIdeal A) := by
      simpa only [ReducedIdeal, TwoSidedIdeal.mem_bot] using h
    exact le_bot_iff.mp ((nilIdeal_le hb).mpr (Set.singleton_subset_iff.mpr (zero_mem _)))
  · intro he x hx
    have h := nilIdeal_reduced ({0} : Set A)
    rw [he] at h
    exact (TwoSidedIdeal.mem_bot A).mp (h x ((TwoSidedIdeal.mem_bot A).mpr hx))

/-- Multiplication by a fixed right factor preserves derivations when it sends every
generator into a reduced ideal. -/
theorem Nil.mul_mem (hx : Nil U x) (hI : ReducedIdeal I)
    (h : ∀ u ∈ U, u * y ∈ I) : x * y ∈ I := by
  induction hx with
  | intro hu => exact h _ hu
  | zero => rw [zero_mul]; exact I.zero_mem
  | add _ _ ih ij => rw [add_mul]; exact I.add_mem ih ij
  | mult z w _ ih =>
    simpa only [mul_assoc] using I.mul_mem_left z _ (hI.insert_factor w ih)
  | red _ ih =>
    apply hI
    rw [pow_two, mul_assoc] at ih
    simpa only [pow_two, mul_assoc] using hI.insert_factor y ih

/-- Theorem 2.4. The two inductions use the same lemma after cyclic rotation. -/
theorem nil_product (hx : Nil (insert a U) x) (hy : Nil (insert b U) y) :
    Nil (insert (a * b) U) (x * y) := by
  have hI := nilIdeal_reduced (insert (a * b) U)
  apply mem_nilIdeal.mp
  apply hx.mul_mem hI
  rintro u (rfl | hu)
  · apply hI.rotate
    apply hy.mul_mem hI
    rintro v (rfl | hv)
    · exact hI.rotate (mem_nilIdeal.mpr (.intro (Set.mem_insert _ _)))
    · exact mem_nilIdeal.mpr (Nil.right _ (.intro (Or.inr hv)))
  · exact mem_nilIdeal.mpr (Nil.right _ (.intro (Or.inr hu)))

/-- Corollary 2.5. -/
theorem nil_inter (hx : Nil (insert a U) x) (hy : Nil (insert b U) x) :
    Nil (insert (a * b) U) x :=
  .red (by rw [pow_two]; exact nil_product hx hy)

end

end Papers.arxiv_2408_09222
