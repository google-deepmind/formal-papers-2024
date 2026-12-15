module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Ryota Kuroki, arXiv:2408.09222v1.
-/

public import Papers.arxiv_2408_09222.Main

/-! # Single and multiple conclusions (Remark 2.7)

The contexts are sets. Each generating sequent allows weakening on both sides.
We prove conservativity directly by interpreting the cut rule using Corollary 2.5.
-/

namespace Papers.arxiv_2408_09222

public section

variable {A : Type*} [Ring A] {U V W : Set A} {x y : A}

/-- Single-conclusion entailment, with structural rules and the four generating axioms. -/
inductive Single : Set A → A → Prop
  | refl {U : Set A} {x : A} : x ∈ U → Single U x
  | mono {U V : Set A} {x : A} : U ⊆ V → Single U x → Single V x
  | cut {U : Set A} {x y : A} : Single U x → Single (insert x U) y → Single U y
  | zero {U : Set A} : Single U 0
  | add {U : Set A} {x y : A} : x ∈ U → y ∈ U → Single U (x + y)
  | mult {U : Set A} {x : A} (z w : A) : x ∈ U → Single U (z * x * w)
  | red {U : Set A} {x : A} : x ^ 2 ∈ U → Single U x

/-- Multiple-conclusion entailment. The last two axioms split a product and exclude unity. -/
inductive Multi : Set A → Set A → Prop
  | refl {U V : Set A} {x : A} : x ∈ U → x ∈ V → Multi U V
  | mono {U V U' V' : Set A} : U ⊆ U' → V ⊆ V' → Multi U V → Multi U' V'
  | cut {U V : Set A} {x : A} : Multi U (insert x V) → Multi (insert x U) V → Multi U V
  | zero {U V : Set A} : 0 ∈ V → Multi U V
  | add {U V : Set A} {x y : A} : x ∈ U → y ∈ U → x + y ∈ V → Multi U V
  | mult {U V : Set A} {x : A} (z w : A) : x ∈ U → z * x * w ∈ V → Multi U V
  | split {U V : Set A} {x y : A} : x * y ∈ U → x ∈ V → y ∈ V → Multi U V
  | one {U V : Set A} : 1 ∈ U → Multi U V

/-- Substitution of derivations for generators. -/
theorem Nil.bind (hx : Nil U x) (h : ∀ u ∈ U, Nil V u) : Nil V x := by
  induction hx with
  | intro hu => exact h _ hu
  | zero => exact .zero
  | add _ _ ih ij => exact .add ih ij
  | mult z w _ ih => exact .mult z w ih
  | red _ ih => exact .red ih

theorem Nil.mono (h : U ⊆ V) (hx : Nil U x) : Nil V x :=
  hx.bind fun _ hu ↦ .intro (h hu)

theorem Nil.cut (hx : Nil U x) (hy : Nil (insert x U) y) : Nil U y := by
  apply hy.bind
  rintro u (rfl | hu)
  · exact hx
  · exact .intro hu

/-- The single-conclusion calculus presents exactly the inductive family. -/
theorem single_iff_nil : Single U x ↔ Nil U x := by
  constructor
  · intro h
    induction h with
    | refl hu => exact .intro hu
    | mono hs _ ih => exact ih.mono hs
    | cut _ _ ih ij => exact ih.cut ij
    | zero => exact .zero
    | add hx hy => exact .add (.intro hx) (.intro hy)
    | mult z w hx => exact .mult z w (.intro hx)
    | red hx => exact .red (.intro hx)
  · intro h
    induction h with
    | intro hu => exact .refl hu
    | zero => exact .zero
    | add _ _ ih ij =>
      exact .cut ih (.cut (.mono (Set.subset_insert _ _) ij)
        (.add (Or.inr (Or.inl rfl)) (Or.inl rfl)))
    | mult z w _ ih => exact .cut ih (.mult z w (Or.inl rfl))
    | red _ ih => exact .cut ih (.red (Or.inl rfl))

/-- Soundness for the interpretation that tests every possible common consequence. -/
theorem Multi.elim_nil (h : Multi U V) (hs : U ⊆ W)
    (hv : ∀ v ∈ V, Nil (insert v W) x) : Nil W x := by
  induction h generalizing W with
  | refl hu hmem => exact Nil.cut (.intro (hs hu)) (hv _ hmem)
  | mono hu hv' _ ih => exact ih (fun _ h ↦ hs (hu h)) fun _ hm ↦ hv _ (hv' hm)
  | @cut U V a _ _ ih ij =>
    apply ih hs
    rintro v (rfl | hm)
    · apply ij (fun _ h ↦ Or.imp_right (@hs _) h)
      intro b hb
      exact (hv b hb).mono (fun _ h ↦ Or.imp_right Or.inr h)
    · exact hv v hm
  | zero hm => exact Nil.cut .zero (hv _ hm)
  | add ha hb hm => exact Nil.cut (.add (.intro (hs ha)) (.intro (hs hb))) (hv _ hm)
  | mult z w ha hm => exact Nil.cut (.mult z w (.intro (hs ha))) (hv _ hm)
  | split hab ha hb => exact Nil.cut (.intro (hs hab)) (nil_inter (hv _ ha) (hv _ hb))
  | one h1 => simpa using (Nil.intro (hs h1)).left x

/-- Remark 2.7. This also applies to arbitrary premise sets since proofs are finitary. -/
theorem conservative : Multi U {x} ↔ Single U x := by
  constructor
  · intro h
    apply single_iff_nil.mpr
    apply h.elim_nil (Set.Subset.refl _)
    intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact .intro (Or.inl rfl)
  · intro h
    induction h with
    | refl hu => exact .refl hu rfl
    | mono hs _ ih => exact .mono hs (Set.Subset.refl _) ih
    | cut _ _ ih ij =>
      exact .cut (.mono (Set.Subset.refl _) (Set.singleton_subset_iff.mpr (Or.inl rfl)) ih) ij
    | zero => exact .zero rfl
    | add hx hy => exact .add hx hy rfl
    | mult z w hx => exact .mult z w hx rfl
    | red hx => exact .split (by rw [← pow_two]; exact hx) rfl rfl

end

end Papers.arxiv_2408_09222
