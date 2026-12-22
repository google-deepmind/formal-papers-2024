/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Roni Con, arXiv:2412.17003v3 (CC-BY-4.0)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roni Con, "Anonymous Shamir's
   Secret Sharing via Reed-Solomon Codes Against Permutations, Insertions, and Deletions",
   arXiv:2412.17003v3, 2024. Original paper copyright (c) 2024 Roni Con, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coding Setup, Permutation-Insdel Robustness, and Anonymous Shamir Secret Sharing

Formalizes Sections 1 and 2 of Roni Con (`arXiv:2412.17003v3`):
- `DistinctSeq`, `eqAsSets`, `rsCode`: distinct-element sequences and `[n, k]` Reed–Solomon codes
- `SubseqRobust` & `clm_correcting_cond`: characterization of `t`-permutation-insdel robustness
  via distinct-element subsequences of length `n - t`
- `FullAnonRampScheme` & `cor_ano_sec_ramp`: fully anonymous `(k - 1, 2k - 1, n)` ramp secret
  sharing from permutation-insdel-robust RS codes with nonzero evaluation points
- `vMatrix` & `prop_algebraic_condition`: necessary and sufficient kernel condition on `V_{I,J}(α)`.
-/

public section

namespace Papers.arxiv_2412_17003

open scoped BigOperators
open Polynomial Matrix

/-! ### Distinct-Element Sequences, RS Codes, and Claim 1.11 -/

/-- A distinct-element sequence of length `ℓ` over `Fin n` (`I ∈ [n]^ℓ` with distinct entries). -/
abbrev DistinctSeq (n ℓ : ℕ) := Fin ℓ ↪ Fin n

/-- Two distinct-element sequences are equal as sets if they have the same image. -/
@[expose] def eqAsSets {n ℓ₁ ℓ₂ : ℕ} (I : DistinctSeq n ℓ₁) (J : DistinctSeq n ℓ₂) : Prop :=
  Finset.univ.image I = Finset.univ.image J

/-- `[n, k]` Reed–Solomon code `RS_{n,k}(α_1, …, α_n)` over a field `F`. -/
@[expose] noncomputable def rsCode {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F) (k : ℕ) :
    Set (Fin n → F) :=
  {c | ∃ f : Polynomial F, f.degree < (k : WithBot ℕ) ∧ ∀ i : Fin n, c i = f.eval (α i)}

/-- `InsdelReach x y t` holds if `y` can be obtained from `x` by at most `t` single-symbol
insertions or deletions. -/
inductive InsdelReach {α : Type*} : List α → List α → ℕ → Prop
  | refl (x : List α) (t : ℕ) : InsdelReach x x t
  | del (l r : List α) (a : α) (y : List α) (t : ℕ) :
      InsdelReach (l ++ r) y t → InsdelReach (l ++ a :: r) y (t + 1)
  | ins (l r : List α) (a : α) (y : List α) (t : ℕ) :
      InsdelReach (l ++ a :: r) y t → InsdelReach (l ++ r) y (t + 1)

private lemma insdelReach_cons {α : Type*} (a : α) {x y : List α} {t : ℕ}
    (h : InsdelReach x y t) : InsdelReach (a :: x) (a :: y) t := by
  induction h with
  | refl x t => exact InsdelReach.refl (a :: x) t
  | del l r b y t _ ih => exact InsdelReach.del (a :: l) r b (a :: y) t ih
  | ins l r b y t _ ih => exact InsdelReach.ins (a :: l) r b (a :: y) t ih

private lemma sublist_insdelReach {α : Type*} {w x : List α} (h : List.Sublist w x) :
    InsdelReach x w (x.length - w.length) := by
  induction h with
  | slnil => exact InsdelReach.refl [] 0
  | @cons l₁ l₂ a h ih =>
    have hle : l₁.length ≤ l₂.length := h.length_le
    rw [List.length_cons, show l₂.length + 1 - l₁.length = (l₂.length - l₁.length) + 1 by omega]
    exact InsdelReach.del [] l₂ a l₁ _ ih
  | @cons_cons l₁ l₂ a _ ih =>
    simpa using insdelReach_cons a ih

private lemma insdelReach_mono {α : Type*} {x y : List α} {t t' : ℕ}
    (h : InsdelReach x y t) (hle : t ≤ t') : InsdelReach x y t' := by
  induction h generalizing t' with
  | refl x _ => exact InsdelReach.refl x t'
  | del l r a y t _ ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [show u + (t + 1) = (u + t) + 1 by omega]
    exact InsdelReach.del l r a y (u + t) (ih (by omega))
  | ins l r a y t _ ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [show u + (t + 1) = (u + t) + 1 by omega]
    exact InsdelReach.ins l r a y (u + t) (ih (by omega))

private lemma sublist_append_cons {α : Type*} {z l r : List α} {a : α}
    (h : List.Sublist z (l ++ a :: r)) :
    List.Sublist z (l ++ r) ∨
      ∃ z₁ z₂, z = z₁ ++ a :: z₂ ∧ List.Sublist z₁ l ∧ List.Sublist z₂ r := by
  induction l generalizing z with
  | nil =>
    simp only [List.nil_append] at h ⊢
    cases h with
    | cons _ h' => exact Or.inl h'
    | cons_cons _ h' => exact Or.inr ⟨[], _, rfl, List.Sublist.refl [], h'⟩
  | cons b l' ih =>
    simp only [List.cons_append] at h ⊢
    cases h with
    | cons _ h' =>
      rcases ih h' with hl | ⟨z₁, z₂, rfl, h1, h2⟩
      · exact Or.inl (List.Sublist.cons b hl)
      · exact Or.inr ⟨z₁, z₂, rfl, List.Sublist.cons b h1, h2⟩
    | cons_cons _ h' =>
      rcases ih h' with hl | ⟨z₁, z₂, rfl, h1, h2⟩
      · exact Or.inl (List.Sublist.cons_cons b hl)
      · exact Or.inr ⟨b :: z₁, z₂, rfl, List.Sublist.cons_cons b h1, h2⟩

private lemma insdelReach_sublist {α : Type*} {x y : List α} {t : ℕ}
    (h : InsdelReach x y t) :
    ∃ (d i : ℕ) (z : List α), d + i ≤ t ∧ List.Sublist z x ∧ List.Sublist z y ∧
      z.length + d = x.length ∧ z.length + i = y.length := by
  induction h with
  | refl x _ => exact ⟨0, 0, x, Nat.zero_le _, List.Sublist.refl x, List.Sublist.refl x, rfl, rfl⟩
  | del l r a y t _ ih =>
    obtain ⟨d, i, z, hdi, hzx, hzy, hlx, hly⟩ := ih
    have hsub : List.Sublist (l ++ r) (l ++ a :: r) :=
      List.Sublist.append_left (List.Sublist.cons a (List.Sublist.refl r)) l
    refine ⟨d + 1, i, z, by omega, hzx.trans hsub, hzy, ?_, hly⟩
    simp only [List.length_append, List.length_cons] at hlx ⊢
    omega
  | ins l r a y t _ ih =>
    obtain ⟨d, i, z, hdi, hzx, hzy, hlx, hly⟩ := ih
    rcases sublist_append_cons hzx with hzl | ⟨z₁, z₂, rfl, hz1, hz2⟩
    · have hlen : z.length ≤ (l ++ r).length := hzl.length_le
      simp only [List.length_append, List.length_cons] at hlx hlen
      refine ⟨d - 1, i, z, by omega, hzl, hzy, ?_, hly⟩
      simp only [List.length_append]
      omega
    · refine ⟨d, i + 1, z₁ ++ z₂, by omega, List.Sublist.append hz1 hz2, ?_, ?_, ?_⟩
      · have hsub : List.Sublist (z₁ ++ z₂) (z₁ ++ a :: z₂) :=
          List.Sublist.append_left (List.Sublist.cons a (List.Sublist.refl z₂)) z₁
        exact hsub.trans hzy
      · simp only [List.length_append, List.length_cons] at hlx ⊢
        omega
      · simp only [List.length_append, List.length_cons] at hly ⊢
        omega

private lemma common_sublist_of_two_sublists {α : Type*} {y z₁ z₂ : List α}
    (h1 : List.Sublist z₁ y) (h2 : List.Sublist z₂ y) :
    ∃ w : List α, List.Sublist w z₁ ∧ List.Sublist w z₂ ∧
      z₁.length + z₂.length ≤ w.length + y.length := by
  induction y generalizing z₁ z₂ with
  | nil =>
    rw [List.sublist_nil.mp h1, List.sublist_nil.mp h2]
    exact ⟨[], List.Sublist.refl [], List.Sublist.refl [], by simp⟩
  | cons b y' ih =>
    cases h1 with
    | cons _ h1' =>
      have h2' : ∃ z₂', List.Sublist z₂' z₂ ∧ List.Sublist z₂' y' ∧ z₂.length ≤ z₂'.length + 1 := by
        cases h2 with
        | cons _ h2a => exact ⟨z₂, List.Sublist.refl _, h2a, by omega⟩
        | @cons_cons z₂' _ _ h2a =>
          exact ⟨z₂', List.Sublist.cons b (List.Sublist.refl _), h2a, by simp⟩
      obtain ⟨z₂', hz2'2, hz2'y, hlen2⟩ := h2'
      obtain ⟨w, hw1, hw2', hwlen⟩ := ih h1' hz2'y
      exact ⟨w, hw1, hw2'.trans hz2'2, by simp only [List.length_cons]; omega⟩
    | @cons_cons z₁' _ _ h1' =>
      cases h2 with
      | cons _ h2' =>
        obtain ⟨w, hw1', hw2, hwlen⟩ := ih (h1'.trans (List.Sublist.refl _)) h2'
        exact ⟨w, hw1'.trans (List.Sublist.cons b (List.Sublist.refl _)), hw2,
          by simp only [List.length_cons]; omega⟩
      | @cons_cons z₂' _ _ h2' =>
        obtain ⟨w, hw1', hw2', hwlen⟩ := ih h1' h2'
        exact ⟨b :: w, List.Sublist.cons_cons b hw1', List.Sublist.cons_cons b hw2',
          by simp only [List.length_cons]; omega⟩

private lemma sublist_map_exists {α β : Type*} {w : List α} {l : List β} {f : β → α}
    (h : List.Sublist w (l.map f)) : ∃ idx : List β, List.Sublist idx l ∧ idx.map f = w := by
  induction l generalizing w with
  | nil =>
    simp only [List.map_nil, List.sublist_nil] at h
    subst h
    exact ⟨[], List.Sublist.refl [], rfl⟩
  | cons b l' ih =>
    simp only [List.map_cons] at h
    cases h with
    | cons _ h' =>
      obtain ⟨idx, hidx, hmap⟩ := ih h'
      exact ⟨idx, List.Sublist.cons b hidx, hmap⟩
    | cons_cons _ h' =>
      obtain ⟨idx, hidx, hmap⟩ := ih h'
      exact ⟨b :: idx, List.Sublist.cons_cons b hidx, by simp [hmap]⟩

/-- A code `C ⊆ Fin n → α` has the `(n - t)`-subsequence property if no two distinct codewords
agree on any injective sequences of length `n - t`. -/
@[expose] def SubseqRobust {α : Type*} {n : ℕ} (C : Set (Fin n → α)) (t : ℕ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ I J : DistinctSeq n (n - t), (fun s ↦ c (I s)) ≠ (fun s ↦ c' (J s))

/-- **Claim 1.8 / 1.11** (`clm:correcting-cond`): A code `C ⊆ α^n` is robust against the
`t`-permutation-insdel adversary (no two distinct codewords `c, c' ∈ C` admit permutations
`π, π'` and a common string `y` reachable from both `π(c)` and `π'(c')` by at most `t`
insertions and deletions) if and only if `SubseqRobust C t` holds. -/
theorem clm_correcting_cond {α : Type*} {n : ℕ} (C : Set (Fin n → α)) (t : ℕ) :
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      ∀ π π' : Equiv.Perm (Fin n), ∀ y : List α,
        InsdelReach (List.ofFn (fun i ↦ c (π i))) y t →
        InsdelReach (List.ofFn (fun i ↦ c' (π' i))) y t → False) ↔
      SubseqRobust C t := by
  constructor
  · intro h c hc c' hc' hne I J heq
    classical
    let w : List α := List.ofFn (fun s : Fin (n - t) ↦ c (I s))
    have hsub_of : ∀ K : Fin (n - t) ↪ Fin n,
        ∃ π : Equiv.Perm (Fin n),
          List.Sublist (List.ofFn (fun s : Fin (n - t) ↦ (fun i ↦ i) (K s)))
            (List.ofFn (fun i : Fin n ↦ π i)) := by
      intro K
      let S₁ : Finset (Fin n) := Finset.univ.image (fun s : Fin (n - t) ↦
        (⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le n t)⟩ : Fin n))
      let S₂ : Finset (Fin n) := Finset.univ.image K
      have hc1 : S₁.card = n - t := by
        rw [Finset.card_image_of_injective _
            (fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)), Finset.card_fin]
      have hc2 : S₂.card = n - t := by
        rw [Finset.card_image_of_injective _ K.injective, Finset.card_fin]
      let eCompl : ↥(Finset.univ \ S₁) ≃ ↥(Finset.univ \ S₂) :=
        Fintype.equivOfCardEq (by simp [Fintype.card_coe, hc1, hc2])
      let f : Fin n → Fin n := fun x ↦
        if hx : x.1 < n - t then K ⟨x.1, hx⟩
        else (eCompl ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by
          obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
          have : s.1 = x.1 := congrArg Fin.val hs
          omega⟩⟩).1
      have hinj : Function.Injective f := by
        intro x y hxy
        by_cases hx : x.1 < n - t <;> by_cases hy : y.1 < n - t
        · simp only [f, dite_eq_left hx, dite_eq_left hy] at hxy
          exact Fin.ext (by simpa using congrArg Fin.val (K.injective hxy))
        · simp only [f, dite_eq_left hx, dite_eq_right hy] at hxy
          have hmem : K ⟨x.1, hx⟩ ∈ Finset.univ \ S₂ := by
            rw [hxy]; exact (eCompl _).2
          exfalso
          exact (Finset.mem_sdiff.mp hmem).2
            (Finset.mem_image.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, rfl⟩)
        · simp only [f, dite_eq_right hx, dite_eq_left hy] at hxy
          have hmem : K ⟨y.1, hy⟩ ∈ Finset.univ \ S₂ := by
            rw [← hxy]; exact (eCompl _).2
          exfalso
          exact (Finset.mem_sdiff.mp hmem).2
            (Finset.mem_image.mpr ⟨⟨y.1, hy⟩, Finset.mem_univ _, rfl⟩)
        · simp only [f, dite_eq_right hx, dite_eq_right hy] at hxy
          exact congrArg Subtype.val (eCompl.injective (Subtype.ext hxy))
      let π := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
      refine ⟨π, ?_⟩
      have hπ : ∀ s : Fin (n - t),
          π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le n t)⟩ = K s := by
        intro s
        simp [π, Equiv.ofBijective_apply, f, s.2]
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      have hpref : (List.finRange (n - t)).map (fun s ↦ K s) =
          ((List.finRange n).take (n - t)).map π := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_finRange] at h1
          simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, Fin.cast_mk]
          exact (hπ ⟨i, h1⟩).symm
      rw [hpref]
      exact (List.take_sublist (n - t) (List.finRange n)).map π
    obtain ⟨π, hπ⟩ := hsub_of I
    obtain ⟨π', hπ'⟩ := hsub_of J
    have hw1 : List.Sublist w (List.ofFn (fun i ↦ c (π i))) := by
      simpa [w, List.ofFn_eq_map, Function.comp_def] using hπ.map c
    have hw2 : List.Sublist w (List.ofFn (fun i ↦ c' (π' i))) := by
      have hw' : w = List.ofFn (fun s : Fin (n - t) ↦ c' (J s)) := by
        dsimp only [w]; congr 1
      rw [hw']
      simpa [List.ofFn_eq_map, Function.comp_def] using hπ'.map c'
    have hr1 : InsdelReach (List.ofFn (fun i ↦ c (π i))) w t :=
      insdelReach_mono (sublist_insdelReach hw1) (by
        simp [w, List.length_ofFn]; omega)
    have hr2 : InsdelReach (List.ofFn (fun i ↦ c' (π' i))) w t :=
      insdelReach_mono (sublist_insdelReach hw2) (by
        simp [w, List.length_ofFn]; omega)
    exact h c hc c' hc' hne π π' w hr1 hr2
  · intro h c hc c' hc' hne π π' y hr1 hr2
    obtain ⟨d₁, i₁, z₁, hdi1, hz1x, hz1y, hlx1, hly1⟩ := insdelReach_sublist hr1
    obtain ⟨d₂, i₂, z₂, hdi2, hz2x, hz2y, hlx2, hly2⟩ := insdelReach_sublist hr2
    obtain ⟨w, hw1, hw2, hwlen⟩ := common_sublist_of_two_sublists hz1y hz2y
    simp only [List.length_ofFn] at hlx1 hlx2
    have hw_ge : n - t ≤ w.length := by omega
    have hwx1 : List.Sublist w (List.ofFn (fun i ↦ c (π i))) := hw1.trans hz1x
    have hwx2 : List.Sublist w (List.ofFn (fun i ↦ c' (π' i))) := hw2.trans hz2x
    rw [List.ofFn_eq_map] at hwx1 hwx2
    obtain ⟨idx1, hidx1, hmap1⟩ := sublist_map_exists hwx1
    obtain ⟨idx2, hidx2, hmap2⟩ := sublist_map_exists hwx2
    have hnodup1 : idx1.Nodup := hidx1.nodup (List.nodup_finRange n)
    have hnodup2 : idx2.Nodup := hidx2.nodup (List.nodup_finRange n)
    have hlen1 : idx1.length = w.length := by rw [← List.length_map (f := fun i ↦ c (π i)), hmap1]
    have hlen2 : idx2.length = w.length := by rw [← List.length_map (f := fun i ↦ c' (π' i)), hmap2]
    let I0 : Fin (n - t) ↪ Fin n :=
      ⟨fun s ↦ idx1[s.1]'(by omega), fun a b hab ↦ by
        have hinj := List.nodup_iff_injective_getElem.mp hnodup1
        exact Fin.ext (by simpa using congrArg Fin.val (@hinj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab))⟩
    let J0 : Fin (n - t) ↪ Fin n :=
      ⟨fun s ↦ idx2[s.1]'(by omega), fun a b hab ↦ by
        have hinj := List.nodup_iff_injective_getElem.mp hnodup2
        exact Fin.ext (by simpa using congrArg Fin.val (@hinj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab))⟩
    have heq : (fun s ↦ c (π (I0 s))) = (fun s ↦ c' (π' (J0 s))) := by
      ext s
      have hs1 : c (π (I0 s)) = w[s.1]'(by omega) := by
        calc c (π (I0 s))
            = (idx1.map (fun i ↦ c (π i)))[s.1]'(by simp [hlen1]; omega) := by
              rw [List.getElem_map]; rfl
          _ = w[s.1]'(by omega) := by simp_rw [hmap1]
      have hs2 : c' (π' (J0 s)) = w[s.1]'(by omega) := by
        calc c' (π' (J0 s))
            = (idx2.map (fun i ↦ c' (π' i)))[s.1]'(by simp [hlen2]; omega) := by
              rw [List.getElem_map]; rfl
          _ = w[s.1]'(by omega) := by simp_rw [hmap2]
      exact hs1.trans hs2.symm
    exact h c hc c' hc' hne (I0.trans π.toEmbedding) (J0.trans π'.toEmbedding) heq

/-! ### Fully Anonymous Ramp Secret Sharing (Definition 1.13 & Corollary 1.18) -/

/-- A `(t, r, n)`-ramp secret sharing scheme over finite field `F` with common share domain `F`
and sharing polynomial `f(X) = s + ∑_{j=1}^{k-1} c_j X^j` (`k = t + 1`). -/
@[expose] noncomputable def shamirShare {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F)
    (k : ℕ) (s : F) (c : Fin (k - 1) → F) : Fin n → F :=
  fun i ↦ s + ∑ j : Fin (k - 1), c j * (α i) ^ (j.1 + 1)

private lemma shamirShare_eq_eval {F : Type*} [Field F] {n k : ℕ} (α : Fin n ↪ F)
    (hk : 1 ≤ k) (s : F) (c : Fin (k - 1) → F) :
    shamirShare α k s c ∈ rsCode α k ∧
      ∃ f : Polynomial F, f.degree < (k : WithBot ℕ) ∧ f.eval 0 = s ∧
        ∀ i : Fin n, shamirShare α k s c i = f.eval (α i) := by
  let f : Polynomial F := C s + ∑ j : Fin (k - 1), C (c j) * X ^ (j.1 + 1)
  have hf_deg : f.degree < (k : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hk)
    · refine (degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j _
      refine (degree_mul_le _ _).trans_lt ?_
      have h1 : (C (c j) : Polynomial F).degree ≤ 0 := degree_C_le
      have h2 : (X ^ (j.1 + 1) : Polynomial F).degree ≤ ((j.1 + 1 : ℕ) : WithBot ℕ) :=
        degree_X_pow_le _
      have hle : (C (c j) : Polynomial F).degree + (X ^ (j.1 + 1) : Polynomial F).degree ≤
          ((j.1 + 1 : ℕ) : WithBot ℕ) := by simpa using add_le_add h1 h2
      exact hle.trans_lt (by exact_mod_cast (by have := j.isLt; omega : j.1 + 1 < k))
  have hf_zero : f.eval 0 = s := by
    dsimp only [f]
    rw [eval_add, eval_C, ← coe_evalRingHom, map_sum]
    simp
  have hf_eval : ∀ i : Fin n, shamirShare α k s c i = f.eval (α i) := by
    intro i
    dsimp only [shamirShare, f]
    rw [eval_add, eval_C, ← coe_evalRingHom, map_sum]
    simp
  exact ⟨⟨f, hf_deg, hf_eval⟩, ⟨f, hf_deg, hf_zero, hf_eval⟩⟩

/-- **Corollary 1.18** (`cor:ano-sec-ramp`): Given an `[n, k]` RS code (`1 ≤ k`, `2k - 1 ≤ n`)
with nonzero evaluation points `α : Fin n ↪ F` robust against `(n - 2k + 1)`-permutation-insdel,
Shamir's scheme `shamirShare α k` is a fully anonymous `(k - 1, 2k - 1, n)`-ramp secret-sharing
scheme:
1. (Share anonymity) For every `s : F`, `ℓ ≤ k - 1`, `I : DistinctSeq n ℓ`, `v : Fin ℓ → F`,
   the number of random vectors `c : Fin (k - 1) → F` with `(shamirShare α k s c) ∘ I = v`
   equals `|F| ^ (k - 1 - ℓ)` (so probability is `|F| ^ (-ℓ)`).
2. (Perfect anonymous reconstruction) Any `2k - 1` shares `w : Fin (2k - 1) → F` produced from
   `shamirShare α k s c` at some distinct sequence `A : DistinctSeq n (2k - 1)` uniquely
   determine `s` without knowing `A`. -/
theorem cor_ano_sec_ramp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k - 1 ≤ n)
    (α : Fin n ↪ F) (hα0 : ∀ i, α i ≠ 0)
    (hrob : SubseqRobust (rsCode α k) (n - (2 * k - 1))) :
    (∀ (s : F) {ℓ : ℕ} (_hℓ : ℓ ≤ k - 1) (I : DistinctSeq n ℓ) (v : Fin ℓ → F),
      (Finset.univ.filter fun c : Fin (k - 1) → F ↦
        (fun j ↦ shamirShare α k s c (I j)) = v).card =
          Fintype.card F ^ (k - 1 - ℓ)) ∧
    (∀ {s₁ s₂ : F} {c₁ c₂ : Fin (k - 1) → F} {A B : DistinctSeq n (2 * k - 1)},
      (fun j ↦ shamirShare α k s₁ c₁ (A j)) = (fun j ↦ shamirShare α k s₂ c₂ (B j)) →
      s₁ = s₂) := by
  constructor
  · intro s ℓ hℓ I v
    obtain ⟨T, hIT, hTcard⟩ : ∃ T : Finset (Fin (k - 1)),
        ∃ e : Fin ℓ ↪ Fin (k - 1), True := by
      exact ⟨Finset.univ, ⟨fun j ↦ ⟨j.1, by omega⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩, trivial⟩
    -- Extend `I : Fin ℓ ↪ Fin n` to `J : Fin (k - 1) ↪ Fin n`
    have hcompl : (k - 1) - ℓ ≤ (Finset.univ \ Finset.univ.image I).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ I.injective, Finset.card_fin]
      omega
    obtain ⟨U, hU, hUcard⟩ := Finset.exists_subset_card_eq hcompl
    let eU : Fin (k - 1 - ℓ) ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    let Jfun : Fin (k - 1) → Fin n := fun j ↦
      if hj : j.1 < ℓ then I ⟨j.1, hj⟩
      else (eU ⟨j.1 - ℓ, by omega⟩).1
    have hJinj : Function.Injective Jfun := by
      intro a b hab
      by_cases ha : a.1 < ℓ <;> by_cases hb : b.1 < ℓ
      · simp only [Jfun, dite_eq_left ha, dite_eq_left hb] at hab
        exact Fin.ext (by simpa using congrArg Fin.val (I.injective hab))
      · simp only [Jfun, dite_eq_left ha, dite_eq_right hb] at hab
        have hmem : (eU ⟨b.1 - ℓ, by omega⟩).1 ∈ Finset.univ \ Finset.univ.image I :=
          hU (eU ⟨b.1 - ℓ, by omega⟩).2
        exfalso
        exact (Finset.mem_sdiff.mp hmem).2
          (Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, hab⟩)
      · simp only [Jfun, dite_eq_right ha, dite_eq_left hb] at hab
        have hmem : (eU ⟨a.1 - ℓ, by omega⟩).1 ∈ Finset.univ \ Finset.univ.image I :=
          hU (eU ⟨a.1 - ℓ, by omega⟩).2
        exfalso
        exact (Finset.mem_sdiff.mp hmem).2
          (Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, hab.symm⟩)
      · simp only [Jfun, dite_eq_right ha, dite_eq_right hb] at hab
        have := eU.injective (Subtype.ext hab)
        have hval : a.1 - ℓ = b.1 - ℓ := congrArg Fin.val this
        exact Fin.ext (by omega)
    let J : DistinctSeq n (k - 1) := ⟨Jfun, hJinj⟩
    let evalJ : (Fin (k - 1) → F) → (Fin (k - 1) → F) :=
      fun c j ↦ ∑ m : Fin (k - 1), c m * (α (J j)) ^ (m.1 + 1)
    have hinjJ : Function.Injective evalJ := by
      intro c₁ c₂ hc
      let p : Polynomial F := ∑ m : Fin (k - 1), C ((c₁ - c₂) m) * X ^ (m.1 + 1)
      have hp_deg : p.degree < (k : WithBot ℕ) := by
        refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro m _
        refine (degree_mul_le _ _).trans_lt ?_
        have h1 : (C ((c₁ - c₂) m) : Polynomial F).degree ≤ 0 := degree_C_le
        have h2 : (X ^ (m.1 + 1) : Polynomial F).degree ≤ ((m.1 + 1 : ℕ) : WithBot ℕ) :=
          degree_X_pow_le _
        have hle : (C ((c₁ - c₂) m) : Polynomial F).degree +
            (X ^ (m.1 + 1) : Polynomial F).degree ≤ ((m.1 + 1 : ℕ) : WithBot ℕ) := by
          simpa using add_le_add h1 h2
        exact hle.trans_lt (by exact_mod_cast (by have := m.isLt; omega : m.1 + 1 < k))
      have hp_eval0 : p.eval 0 = 0 := by
        change (evalRingHom 0) p = 0
        simp [p]
      have hp_evalJ : ∀ m : Fin (k - 1), p.eval (α (J m)) = 0 := by
        intro m
        have hsub : p.eval (α (J m)) = evalJ c₁ m - evalJ c₂ m := by
          dsimp only [p, evalJ]
          rw [← coe_evalRingHom, map_sum]
          simp [sub_mul, Finset.sum_sub_distrib]
        rw [hsub, congrFun hc m, sub_self]
      let rootsSet : Finset F := insert 0 (Finset.univ.image fun m : Fin (k - 1) ↦ α (J m))
      have h0_notin : (0 : F) ∉ Finset.univ.image fun m : Fin (k - 1) ↦ α (J m) := by
        intro hmem
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
        exact hα0 (J m) hm
      have hroots_card : rootsSet.card = k := by
        rw [Finset.card_insert_of_notMem h0_notin,
          Finset.card_image_of_injective _ (fun a b h ↦ J.injective (α.injective h)),
          Finset.card_fin]
        omega
      have hp0 : p = 0 := by
        by_contra hnz
        have hsub : rootsSet ⊆ p.roots.toFinset := by
          intro x hx
          rw [Multiset.mem_toFinset, mem_roots hnz, IsRoot.def]
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hp_eval0
          · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx'
            exact hp_evalJ m
        have hcard := (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le _).trans (card_roots' _))
        have hdeg : (p.natDegree : WithBot ℕ) < (k : WithBot ℕ) := by
          rw [← degree_eq_natDegree hnz]
          exact hp_deg
        have hdeg' : p.natDegree < k := WithBot.coe_lt_coe.mp hdeg
        omega
      ext m
      have hm := congrArg (fun q : Polynomial F ↦ q.coeff (m.1 + 1)) hp0
      have hcoeff_sum : p.coeff (m.1 + 1) =
          ∑ r : Fin (k - 1), (C ((c₁ - c₂) r) * X ^ (r.1 + 1)).coeff (m.1 + 1) :=
        map_sum (lcoeff F (m.1 + 1)) _ Finset.univ
      rw [hcoeff_sum, coeff_zero] at hm
      simp only [coeff_C_mul_X_pow] at hm
      have hite : ∑ r : Fin (k - 1),
          (if m.1 + 1 = r.1 + 1 then (c₁ - c₂) r else 0) = (c₁ - c₂) m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro r _ hrm
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hrm (Fin.ext (by omega))))]
        · intro h
          exact False.elim (h (Finset.mem_univ m))
      rw [hite, Pi.sub_apply, sub_eq_zero] at hm
      exact hm
    have hbijJ : Function.Bijective evalJ :=
      (Fintype.bijective_iff_injective_and_card evalJ).mpr ⟨hinjJ, rfl⟩
    let eJ := Equiv.ofBijective evalJ hbijJ
    let v' : Fin ℓ → F := fun j ↦ v j - s
    have hcard1 :
        (Finset.univ.filter fun c : Fin (k - 1) → F ↦
          (fun j ↦ shamirShare α k s c (I j)) = v).card =
        (Finset.univ.filter fun g : Fin (k - 1) → F ↦
          ∀ j : Fin ℓ, g ⟨j.1, by omega⟩ = v' j).card := by
      refine Finset.card_bij (fun c _ ↦ eJ c) (fun c hc ↦ ?_)
        (fun c₁ _ c₂ _ h ↦ eJ.injective h) (fun g hg ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro j
        have hj := congrFun hc j
        change evalJ c ⟨j.1, by omega⟩ = v j - s
        have hJ_eq : J ⟨j.1, by omega⟩ = I j := by
          simp [J, Jfun, j.2]
        simp only [evalJ, hJ_eq]
        simp only [shamirShare] at hj
        exact eq_sub_of_add_eq' hj
      · refine ⟨eJ.symm g, ?_, eJ.apply_symm_apply g⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        ext j
        have hJ_eq : J ⟨j.1, by omega⟩ = I j := by
          simp [J, Jfun, j.2]
        have happly : evalJ (eJ.symm g) ⟨j.1, by omega⟩ = g ⟨j.1, by omega⟩ :=
          congrFun (eJ.apply_symm_apply g) ⟨j.1, by omega⟩
        simp only [evalJ] at happly
        rw [shamirShare, ← hJ_eq, happly, hg j]
        simp [v']
    rw [hcard1]
    let restIdx := Fin (k - 1 - ℓ)
    have hcard2 :
        (Finset.univ.filter fun g : Fin (k - 1) → F ↦
          ∀ j : Fin ℓ, g ⟨j.1, by omega⟩ = v' j).card = Fintype.card (restIdx → F) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g _ r ↦ g ⟨ℓ + r.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun g₁ hg₁ g₂ hg₂ h ↦ ?_) (fun f _ ↦ ?_)
      · ext m
        by_cases hm : m.1 < ℓ
        · exact ((Finset.mem_filter.mp hg₁).2 ⟨m.1, hm⟩).trans
            ((Finset.mem_filter.mp hg₂).2 ⟨m.1, hm⟩).symm
        · have hm_eq : (⟨ℓ + (m.1 - ℓ), by omega⟩ : Fin (k - 1)) = m :=
            Fin.ext (by dsimp; omega)
          simpa [hm_eq] using congrFun h ⟨m.1 - ℓ, by omega⟩
      · refine ⟨fun m ↦ if hm : m.1 < ℓ then v' ⟨m.1, hm⟩ else f ⟨m.1 - ℓ, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j
          simp [j.2]
        · ext r
          have hnot : ¬ (ℓ + r.1 < ℓ) := by omega
          simp [hnot]
    rw [hcard2, Fintype.card_fun, Fintype.card_fin]
  · intro s₁ s₂ c₁ c₂ A B heq
    obtain ⟨hc1, f₁, hf1_deg, hf1_0, hf1_eval⟩ := shamirShare_eq_eval α hk s₁ c₁
    obtain ⟨hc2, f₂, hf2_deg, hf2_0, hf2_eval⟩ := shamirShare_eq_eval α hk s₂ c₂
    have hlen : n - (n - (2 * k - 1)) = 2 * k - 1 := by omega
    let castEmb : Fin (n - (n - (2 * k - 1))) ≃ Fin (2 * k - 1) := Fin.castOrderIso hlen |>.toEquiv
    have hsame : shamirShare α k s₁ c₁ = shamirShare α k s₂ c₂ := by
      by_contra hne
      exact hrob _ hc1 _ hc2 hne (castEmb.toEmbedding.trans A) (castEmb.toEmbedding.trans B)
        (by ext j; exact congrFun heq (castEmb j))
    have hfeq : f₁ = f₂ := by
      by_contra hne
      have hle : k ≤ n := by omega
      have hsub : Finset.univ.image α ⊆ (f₁ - f₂).roots.toFinset := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot.def, eval_sub,
          sub_eq_zero, ← hf1_eval i, ← hf2_eval i, hsame]
      have hcard : n ≤ (f₁ - f₂).natDegree := by
        calc
          n = (Finset.univ.image α).card := by
              rw [Finset.card_image_of_injective _ α.injective, Finset.card_fin]
          _ ≤ (f₁ - f₂).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (f₁ - f₂).roots.card := Multiset.toFinset_card_le _
          _ ≤ (f₁ - f₂).natDegree := card_roots' _
      have hdeg : ((f₁ - f₂).natDegree : WithBot ℕ) < (k : WithBot ℕ) := by
        rw [← degree_eq_natDegree (sub_ne_zero.mpr hne)]
        exact (degree_sub_le _ _).trans_lt (max_lt hf1_deg hf2_deg)
      have hdeg' : (f₁ - f₂).natDegree < k := WithBot.coe_lt_coe.mp hdeg
      omega
    rw [← hf1_0, ← hf2_0, hfeq]

/-! ### Section 2.2: V-Matrices and Proposition 2.5 -/

/-- The `(2k - 1) × (2k - 1)` matrix `V_{I,J}(α)` from Definition 2.1 (`matrix`):
column `0` is all `1`s, columns `1..(k-1)` are `α_{I_r}^j`, and columns `k..(2k-2)` are
`α_{J_r}^{j - k + 1}`. -/
@[expose] def vMatrix {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R) (k : ℕ)
    (I J : DistinctSeq n (2 * k - 1)) :
    Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) R :=
  fun r c ↦
    if c.1 = 0 then 1
    else if c.1 < k then (α (I r)) ^ c.1
    else (α (J r)) ^ (c.1 - k + 1)

/-- Predicate that a vector `v : Fin (2k - 1) → F` has the canonical equal-polynomial form
`(0, f_1, ..., f_{k-1}, -f_1, ..., -f_{k-1})`. -/
@[expose] def IsCanonicalKernelVec {F : Type*} [Ring F] {k : ℕ}
    (v : Fin (2 * k - 1) → F) : Prop :=
  ∃ (h0 : 0 < 2 * k - 1), v ⟨0, h0⟩ = 0 ∧
    ∀ j : Fin (k - 1),
      v ⟨j.1 + 1, by omega⟩ + v ⟨j.1 + k, by omega⟩ = 0

/-- **Proposition 2.5** (`prop:algebraic-condition`): Let `α : Fin n ↪ F` be distinct points and
`1 ≤ k`, `2k - 1 ≤ n`. Then `RS_{n,k}(α)` is robust against `(n - 2k + 1)`-permutation-insdel
if and only if for every `I, J : DistinctSeq n (2k - 1)`, either `det (vMatrix α k I J) ≠ 0`
or every vector in the right kernel of `vMatrix α k I J` is canonical. -/
theorem prop_algebraic_condition {F : Type*} [Field F] {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k - 1 ≤ n)
    (α : Fin n ↪ F) :
    (∀ I J : DistinctSeq n (2 * k - 1),
      (vMatrix α k I J).det ≠ 0 ∨
        ∀ v : Fin (2 * k - 1) → F, (vMatrix α k I J) *ᵥ v = 0 → IsCanonicalKernelVec v) ↔
      SubseqRobust (rsCode α k) (n - (2 * k - 1)) := by
  have hlen : n - (n - (2 * k - 1)) = 2 * k - 1 := by omega
  let castEmb : Fin (n - (n - (2 * k - 1))) ≃ Fin (2 * k - 1) := Fin.castOrderIso hlen |>.toEquiv
  constructor
  · intro hcond c ⟨f, hf_deg, hf_eval⟩ c' ⟨g, hg_deg, hg_eval⟩ hne I J heq
    let I' : DistinctSeq n (2 * k - 1) := castEmb.symm.toEmbedding.trans I
    let J' : DistinctSeq n (2 * k - 1) := castEmb.symm.toEmbedding.trans J
    let v : Fin (2 * k - 1) → F := fun j ↦
      if j.1 = 0 then f.coeff 0 - g.coeff 0
      else if j.1 < k then f.coeff j.1
      else -(g.coeff (j.1 - k + 1))
    have hv_ker : (vMatrix α k I' J') *ᵥ v = 0 := by
      ext r
      simp only [mulVec, dotProduct, Pi.zero_apply]
      have hmul_row :
          ∑ j : Fin (2 * k - 1), vMatrix α k I' J' r j * v j =
            f.eval (α (I' r)) - g.eval (α (J' r)) := by
        have hfx : f.eval (α (I' r)) = f.coeff 0 +
            ∑ j : Fin (k - 1), f.coeff (j.1 + 1) * (α (I' r)) ^ (j.1 + 1) := by
          have hf_nat : f.natDegree < k := by
            by_cases hf0 : f = 0
            · simp [hf0]; omega
            · have h := hf_deg; rw [degree_eq_natDegree hf0] at h
              exact WithBot.coe_lt_coe.mp h
          rw [eval_eq_sum_range' hf_nat,
            show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega,
            Finset.sum_range_succ']
          rw [add_comm, pow_zero, mul_one, ← Fin.sum_univ_eq_sum_range]
        have hgx : g.eval (α (J' r)) = g.coeff 0 +
            ∑ j : Fin (k - 1), g.coeff (j.1 + 1) * (α (J' r)) ^ (j.1 + 1) := by
          have hg_nat : g.natDegree < k := by
            by_cases hg0 : g = 0
            · simp [hg0]; omega
            · have h := hg_deg; rw [degree_eq_natDegree hg0] at h
              exact WithBot.coe_lt_coe.mp h
          rw [eval_eq_sum_range' hg_nat,
            show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega,
            Finset.sum_range_succ']
          rw [add_comm, pow_zero, mul_one, ← Fin.sum_univ_eq_sum_range]
        rw [hfx, hgx]
        have hsplit :
            ∑ j : Fin (2 * k - 1), vMatrix α k I' J' r j * v j =
              (f.coeff 0 - g.coeff 0) +
              (∑ j : Fin (k - 1), f.coeff (j.1 + 1) * (α (I' r)) ^ (j.1 + 1)) +
              (∑ j : Fin (k - 1), -(g.coeff (j.1 + 1) * (α (J' r)) ^ (j.1 + 1))) := by
          have hlen1 : (2 * k - 2) + 1 = 2 * k - 1 := by omega
          let eCast : Fin ((2 * k - 2) + 1) ≃ Fin (2 * k - 1) :=
            (Fin.castOrderIso hlen1).toEquiv
          rw [← Equiv.sum_comp eCast]
          rw [Fin.sum_univ_succAbove _ 0]
          have hhead : vMatrix α k I' J' r (eCast 0) * v (eCast 0) = f.coeff 0 - g.coeff 0 := by
            have h0val : (eCast 0).1 = 0 := rfl
            simp only [vMatrix, v, h0val, ↓reduceIte, one_mul]
          rw [hhead]
          have htail :
              ∑ j : Fin (2 * k - 2),
                  vMatrix α k I' J' r (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove j)) *
                    v (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove j)) =
                (∑ j : Fin (k - 1), f.coeff (j.1 + 1) * (α (I' r)) ^ (j.1 + 1)) +
                (∑ j : Fin (k - 1), -(g.coeff (j.1 + 1) * (α (J' r)) ^ (j.1 + 1))) := by
            have heq_len : 2 * k - 2 = (k - 1) + (k - 1) := by omega
            let e : Fin (2 * k - 2) ≃ Fin (k - 1) ⊕ Fin (k - 1) :=
              (Fin.castOrderIso heq_len).toEquiv.trans finSumFinEquiv.symm
            rw [← Equiv.sum_comp e.symm]
            rw [Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hval : (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inl j)))).1 =
                  j.1 + 1 := by
                simp [eCast, e, Fin.succAbove]
              have hlt : j.1 + 1 < k := by have := j.isLt; omega
              have hne0 : j.1 + 1 ≠ 0 := by omega
              simp only [vMatrix, v, hval, hne0, ↓reduceIte, hlt, mul_comm]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hval : (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inr j)))).1 =
                  k + j.1 := by
                simp [eCast, e, Fin.succAbove]; omega
              have hne0 : k + j.1 ≠ 0 := by omega
              have hnlt : ¬ (k + j.1 < k) := by omega
              have hsub : k + j.1 - k + 1 = j.1 + 1 := by omega
              simp only [vMatrix, v, hval, hne0, ↓reduceIte, hnlt, hsub, neg_mul, mul_comm]
          rw [htail, add_assoc]
        rw [hsplit]
        simp only [Finset.sum_neg_distrib]
        ring
      rw [hmul_row, ← hf_eval (I' r), ← hg_eval (J' r)]
      have hr : c (I' r) = c' (J' r) := congrFun heq (castEmb.symm r)
      rw [hr, sub_self]
    have hv_can : IsCanonicalKernelVec v := by
      rcases hcond I' J' with hdet | hker
      · have hv0 : v = 0 := by
          have := congrArg ((vMatrix α k I' J')⁻¹ *ᵥ ·) hv_ker
          simpa [Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using this
        refine ⟨by omega, ?_, fun j ↦ ?_⟩
        · simp [hv0]
        · simp [hv0]
      · exact hker v hv_ker
    obtain ⟨_, h0, hrest⟩ := hv_can
    have hfg : f = g := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have := h0
        simp only [v, ↓reduceIte, sub_eq_zero] at this
        exact this
      · by_cases hmk : m < k
        · have hj := hrest ⟨m - 1, by omega⟩
          have h1 : m - 1 + 1 = m := by omega
          have h2 : m - 1 + k ≠ 0 := by omega
          have h3 : ¬ (m - 1 + k < k) := by omega
          have h4 : m - 1 + k - k + 1 = m := by omega
          simp only [v, hm0, ↓reduceIte, h1, hmk, h2, h3, h4] at hj
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hj)
        · have hf_nat : f.natDegree < k := by
            by_cases hf0 : f = 0
            · simp [hf0]; omega
            · rw [degree_eq_natDegree hf0] at hf_deg
              exact WithBot.coe_lt_coe.mp hf_deg
          have hg_nat : g.natDegree < k := by
            by_cases hg0 : g = 0
            · simp [hg0]; omega
            · rw [degree_eq_natDegree hg0] at hg_deg
              exact WithBot.coe_lt_coe.mp hg_deg
          rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    apply hne
    ext i
    rw [hf_eval i, hg_eval i, hfg]
  · intro hrob I J
    classical
    by_cases hdet : (vMatrix α k I J).det ≠ 0
    · exact Or.inl hdet
    · right
      intro v hv_ker
      by_contra hnot
      let f : Polynomial F :=
        C (v ⟨0, by omega⟩) + ∑ j : Fin (k - 1), C (v ⟨j.1 + 1, by omega⟩) * X ^ (j.1 + 1)
      let g : Polynomial F :=
        ∑ j : Fin (k - 1), C (-(v ⟨j.1 + k, by omega⟩)) * X ^ (j.1 + 1)
      have hf_deg : f.degree < (k : WithBot ℕ) := by
        refine (degree_add_le _ _).trans_lt
          (max_lt (degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hk)) ?_)
        refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro j _
        refine (degree_mul_le _ _).trans_lt ?_
        have h1 : (C (v ⟨j.1 + 1, by omega⟩) : Polynomial F).degree ≤ 0 := degree_C_le
        have h2 : (X ^ (j.1 + 1) : Polynomial F).degree ≤ ((j.1 + 1 : ℕ) : WithBot ℕ) :=
          degree_X_pow_le _
        have hle : (C (v ⟨j.1 + 1, by omega⟩) : Polynomial F).degree +
            (X ^ (j.1 + 1) : Polynomial F).degree ≤ ((j.1 + 1 : ℕ) : WithBot ℕ) := by
          simpa using add_le_add h1 h2
        exact hle.trans_lt (by exact_mod_cast (by have hj := j.isLt; omega : j.1 + 1 < k))
      have hg_deg : g.degree < (k : WithBot ℕ) := by
        refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro j _
        refine (degree_mul_le _ _).trans_lt ?_
        have h1 : (C (-(v ⟨j.1 + k, by omega⟩)) : Polynomial F).degree ≤ 0 := degree_C_le
        have h2 : (X ^ (j.1 + 1) : Polynomial F).degree ≤ ((j.1 + 1 : ℕ) : WithBot ℕ) :=
          degree_X_pow_le _
        have hle : (C (-(v ⟨j.1 + k, by omega⟩)) : Polynomial F).degree +
            (X ^ (j.1 + 1) : Polynomial F).degree ≤ ((j.1 + 1 : ℕ) : WithBot ℕ) := by
          simpa using add_le_add h1 h2
        exact hle.trans_lt (by exact_mod_cast (by have hj := j.isLt; omega : j.1 + 1 < k))
      have hfg_ne : f ≠ g := by
        intro heq
        apply hnot
        refine ⟨by omega, ?_, fun j ↦ ?_⟩
        · have hc0 := congrArg (fun q : Polynomial F ↦ q.coeff 0) heq
          have hg0 : g.coeff 0 = 0 := by
            have hsum : g.coeff 0 = ∑ j : Fin (k - 1),
                (C (-(v ⟨j.1 + k, by omega⟩)) * X ^ (j.1 + 1)).coeff 0 :=
              map_sum (lcoeff F 0) _ Finset.univ
            rw [hsum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp
          have hf0 : f.coeff 0 = v ⟨0, by omega⟩ := by
            have hsum : (∑ j : Fin (k - 1),
                C (v ⟨j.1 + 1, by omega⟩) * X ^ (j.1 + 1)).coeff 0 = 0 := by
              change (lcoeff F 0) (∑ j : Fin (k - 1),
                C (v ⟨j.1 + 1, by omega⟩) * X ^ (j.1 + 1)) = 0
              rw [map_sum]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              simp
            rw [coeff_add, coeff_C_zero, hsum, add_zero]
          rw [← hf0, ← hg0, hc0]
        · have hcj := congrArg (fun q : Polynomial F ↦ q.coeff (j.1 + 1)) heq
          have hf_j : f.coeff (j.1 + 1) = v ⟨j.1 + 1, by omega⟩ := by
            have hsum : (∑ m : Fin (k - 1),
                C (v ⟨m.1 + 1, by omega⟩) * X ^ (m.1 + 1)).coeff (j.1 + 1) =
                  v ⟨j.1 + 1, by omega⟩ := by
              change (lcoeff F (j.1 + 1)) (∑ m : Fin (k - 1),
                C (v ⟨m.1 + 1, by omega⟩) * X ^ (m.1 + 1)) = v ⟨j.1 + 1, by omega⟩
              rw [map_sum]
              simp only [lcoeff_apply, coeff_C_mul_X_pow]
              rw [Finset.sum_eq_single j]
              · simp
              · intro m _ hmj
                have hneq : ¬ (j.1 + 1 = m.1 + 1) := fun h ↦ hmj (Fin.ext (by omega))
                rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneq h))]
              · intro h
                exact False.elim (h (Finset.mem_univ j))
            rw [coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h ↦ by simp at h), hsum, zero_add]
          have hg_j : g.coeff (j.1 + 1) = -(v ⟨j.1 + k, by omega⟩) := by
            change (lcoeff F (j.1 + 1)) (∑ m : Fin (k - 1),
              C (-(v ⟨m.1 + k, by omega⟩)) * X ^ (m.1 + 1)) = -(v ⟨j.1 + k, by omega⟩)
            rw [map_sum]
            simp only [lcoeff_apply, coeff_C_mul_X_pow]
            rw [Finset.sum_eq_single j]
            · simp
            · intro m _ hmj
              have hneq : ¬ (j.1 + 1 = m.1 + 1) := fun h ↦ hmj (Fin.ext (by omega))
              rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneq h))]
            · intro h
              exact False.elim (h (Finset.mem_univ j))
          calc
            v ⟨j.1 + 1, by omega⟩ + v ⟨j.1 + k, by omega⟩
                = f.coeff (j.1 + 1) - g.coeff (j.1 + 1) := by rw [hf_j, hg_j]; ring
            _ = 0 := by rw [hcj, sub_self]
      let c : Fin n → F := fun i ↦ f.eval (α i)
      let c' : Fin n → F := fun i ↦ g.eval (α i)
      have hcc'_ne : c ≠ c' := by
        intro heq
        apply hfg_ne
        by_contra hne
        have hsub : Finset.univ.image α ⊆ (f - g).roots.toFinset := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot.def, eval_sub,
            sub_eq_zero]
          exact congrFun heq i
        have hcard : n ≤ (f - g).natDegree := by
          calc
            n = (Finset.univ.image α).card := by
                rw [Finset.card_image_of_injective _ α.injective, Finset.card_fin]
            _ ≤ (f - g).roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
            _ ≤ (f - g).natDegree := card_roots' _
        have hdeg : ((f - g).natDegree : WithBot ℕ) < (k : WithBot ℕ) := by
          rw [← degree_eq_natDegree (sub_ne_zero.mpr hne)]
          exact (degree_sub_le _ _).trans_lt (max_lt hf_deg hg_deg)
        have hdeg' : (f - g).natDegree < k := WithBot.coe_lt_coe.mp hdeg
        omega
      have heq_sub : (fun s ↦ c ((castEmb.toEmbedding.trans I) s)) =
          (fun s ↦ c' ((castEmb.toEmbedding.trans J) s)) := by
        ext s
        let r := castEmb s
        have hr_ker := congrFun hv_ker r
        simp only [mulVec, dotProduct, Pi.zero_apply] at hr_ker
        have hdiff : f.eval (α (I r)) - g.eval (α (J r)) =
            ∑ j : Fin (2 * k - 1), vMatrix α k I J r j * v j := by
          have hk2 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
          let eCast : Fin ((2 * k - 2) + 1) ≃ Fin (2 * k - 1) := (Fin.castOrderIso hk2.symm).toEquiv
          conv_rhs =>
            rw [← Equiv.sum_comp eCast]
            rw [Fin.sum_univ_succAbove
              (fun i : Fin ((2 * k - 2) + 1) ↦ vMatrix α k I J r (eCast i) * v (eCast i))
              (0 : Fin ((2 * k - 2) + 1))]
          have hhead : vMatrix α k I J r (eCast 0) * v (eCast 0) = v ⟨0, by omega⟩ := by
            have he0 : eCast 0 = ⟨0, by omega⟩ := Fin.ext (by simp [eCast])
            rw [he0]
            simp [vMatrix]
          rw [hhead]
          have htail :
              ∑ j : Fin (2 * k - 2),
                  vMatrix α k I J r (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove j)) *
                    v (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove j)) =
                (∑ j : Fin (k - 1), v ⟨j.1 + 1, by omega⟩ * (α (I r)) ^ (j.1 + 1)) +
                (∑ j : Fin (k - 1), v ⟨j.1 + k, by omega⟩ * (α (J r)) ^ (j.1 + 1)) := by
            have heq_len : 2 * k - 2 = (k - 1) + (k - 1) := by omega
            let e : Fin (2 * k - 2) ≃ Fin (k - 1) ⊕ Fin (k - 1) :=
              (Fin.castOrderIso heq_len).toEquiv.trans finSumFinEquiv.symm
            rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hval : (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inl j)))).1 =
                  j.1 + 1 := by
                simp [eCast, e, Fin.succAbove]
              have hlt : j.1 + 1 < k := by have := j.isLt; omega
              have hne0 : j.1 + 1 ≠ 0 := by omega
              rw [vMatrix]
              simp only [hval, hne0, ↓reduceIte, hlt]
              have hj_eq : eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inl j))) =
                  ⟨j.1 + 1, by omega⟩ := Fin.ext hval
              rw [hj_eq, mul_comm]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hval : (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inr j)))).1 =
                  k + j.1 := by
                simp [eCast, e, Fin.succAbove]; omega
              have hne0 : k + j.1 ≠ 0 := by omega
              have hnlt : ¬ (k + j.1 < k) := by omega
              have hsub : k + j.1 - k + 1 = j.1 + 1 := by omega
              rw [vMatrix]
              simp only [hval, hne0, ↓reduceIte, hnlt, hsub]
              have hj_eq : eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inr j))) =
                  ⟨j.1 + k, by omega⟩ := Fin.ext (by rw [hval]; dsimp; omega)
              rw [hj_eq, mul_comm]
          rw [htail]
          have hf_ev : f.eval (α (I r)) = v ⟨0, by omega⟩ +
              ∑ j : Fin (k - 1), v ⟨j.1 + 1, by omega⟩ * (α (I r)) ^ (j.1 + 1) := by
            simp only [f, eval_add, eval_C]
            congr 1
            change (evalRingHom (α (I r))) (∑ j : Fin (k - 1),
              C (v ⟨j.1 + 1, by omega⟩) * X ^ (j.1 + 1)) = _
            rw [map_sum]
            simp
          have hg_ev : g.eval (α (J r)) =
              ∑ j : Fin (k - 1), -(v ⟨j.1 + k, by omega⟩) * (α (J r)) ^ (j.1 + 1) := by
            change (evalRingHom (α (J r))) (∑ j : Fin (k - 1),
              C (-(v ⟨j.1 + k, by omega⟩)) * X ^ (j.1 + 1)) = _
            rw [map_sum]
            simp
          rw [hf_ev, hg_ev]
          simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
          rw [add_assoc]
        exact sub_eq_zero.mp (hdiff.trans hr_ker)
      exact hrob c ⟨f, hf_deg, fun _ ↦ rfl⟩ c' ⟨g, hg_deg, fun _ ↦ rfl⟩ hcc'_ne
        (castEmb.toEmbedding.trans I) (castEmb.toEmbedding.trans J) heq_sub

end Papers.arxiv_2412_17003

end
