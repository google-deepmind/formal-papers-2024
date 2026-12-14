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

public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Schwartz–Zippel Lemma and Existence of Robust RS Evaluation Points (Section 3.1 & 3.3)

This module formalizes:
- `sz_lemma` (Lemma 3.1): multivariate Schwartz–Zippel lemma over a finite field.
- `prop_existence_first_cond` (Proposition 3.11 / `prop:existance-first-cond`): existence of
  pairwise distinct evaluation points over a sufficiently large finite field satisfying the
  determinant condition for all `(I, J)` with at most `k` minimal equal sub-pairs.
-/

@[expose] public section

namespace Papers.arxiv_2412_17003

open Matrix MvPolynomial

/-! ### Schwartz–Zippel Lemma (Lemma 3.1) -/

/-- **Lemma 3.1** (`lem:sz-lemma`): Over any finite field `F`, a nonzero multivariate polynomial
`P : MvPolynomial (Fin m) F` of total degree at most `d` has at most `d * |F|^(m - 1)` roots in
`F^m` (for `m ≥ 1`). -/
theorem sz_lemma {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (P : MvPolynomial (Fin m) F) (hP : P ≠ 0) (d : ℕ)
    (hdeg : P.totalDegree ≤ d) :
    (Finset.univ.filter fun a : Fin m → F ↦ MvPolynomial.eval a P = 0).card ≤
      d * Fintype.card F ^ (m - 1) := by
  induction m, hm using Nat.le_induction generalizing d with
  | base =>
    let φ : MvPolynomial (Fin 1) F →+* Polynomial F :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
    let ψ : Polynomial F →+* MvPolynomial (Fin 1) F :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have hψφ : ∀ Q : MvPolynomial (Fin 1) F, ψ (φ Q) = Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp [φ, ψ]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [map_mul, map_mul, hp]
        simp [φ, ψ]
    have hp_ne : φ P ≠ 0 := fun h ↦ hP (by rw [← hψφ P, h, map_zero])
    have hp_deg : (φ P).natDegree ≤ P.totalDegree := by
      have hsum : φ P = ∑ μ ∈ P.support, Polynomial.C (P.coeff μ) * Polynomial.X ^ (μ 0) := by
        conv_lhs => rw [P.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp only [φ, monomial_eq, map_mul, map_finsuppProd, eval₂Hom_C]
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
        simp
      rw [hsum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have hμ_le : μ 0 ≤ μ.sum fun _ e ↦ e := by
        by_cases h0 : (0 : Fin 1) ∈ μ.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
        · rw [Finsupp.notMem_support_iff.mp h0]
          exact Nat.zero_le _
      exact hμ_le.trans (Finset.le_sup (f := fun s : Fin 1 →₀ ℕ ↦ s.sum fun _ e ↦ e) hμ)
    have heval : ∀ (Q : MvPolynomial (Fin 1) F) (y : F),
        (φ Q).eval y = MvPolynomial.eval (fun _ ↦ y) Q := by
      intro Q y
      induction Q using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [map_mul, Polynomial.eval_mul, hp]
        simp [φ]
    have hcard : (Finset.univ.filter fun a : Fin 1 → F ↦ MvPolynomial.eval a P = 0).card ≤
        (φ P).roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun a ↦ a 0) (fun a ha ↦ ?_)
        (fun a _ b _ hab ↦ by ext i; rw [Subsingleton.elim i 0]; exact hab)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have heval' : (φ P).eval (a 0) = MvPolynomial.eval (fun _ ↦ a 0) P := heval P (a 0)
      change a 0 ∈ (φ P).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, heval']
      have ha_eq : (fun _ : Fin 1 ↦ a 0) = a :=
        funext fun i ↦ congrArg a (Subsingleton.elim i 0).symm
      rw [ha_eq]
      exact ha
    calc (Finset.univ.filter fun a : Fin 1 → F ↦ MvPolynomial.eval a P = 0).card
        ≤ (φ P).roots.toFinset.card := hcard
      _ ≤ (φ P).roots.card := Multiset.toFinset_card_le _
      _ ≤ (φ P).natDegree := Polynomial.card_roots' (φ P)
      _ ≤ P.totalDegree := hp_deg
      _ ≤ d := hdeg
      _ = d * Fintype.card F ^ (1 - 1) := by simp
  | succ m hm ih =>
    let Q : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m P
    have hQ_ne : Q ≠ 0 :=
      fun h ↦ hP ((MvPolynomial.finSuccEquiv F m).injective (by simpa [Q] using h))
    let r : ℕ := Q.natDegree
    let L : MvPolynomial (Fin m) F := Q.leadingCoeff
    have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hdeg_sum : r + L.totalDegree ≤ d := by
      have hL_le : r + L.totalDegree ≤ P.totalDegree := by
        obtain ⟨s, hs, hs_eq⟩ := Finset.exists_mem_eq_sup L.support
          (MvPolynomial.support_nonempty.mpr hL_ne) (fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e)
        have hL_deg : L.totalDegree = s.sum (fun _ e ↦ e) := hs_eq
        rw [hL_deg]
        have hmem_supp : Finsupp.cons r s ∈ P.support := by
          rw [MvPolynomial.mem_support_iff] at hs ⊢
          rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
          exact hs
        have hsum_cons : (Finsupp.cons r s).sum (fun _ e ↦ e) = r + s.sum (fun _ e ↦ e) := by
          simp [Finsupp.sum_cons]
        rw [← hsum_cons]
        exact Finset.le_sup (f := fun μ : Fin (m + 1) →₀ ℕ ↦ μ.sum fun _ e ↦ e) hmem_supp
      exact hL_le.trans hdeg
    let eFin : (Fin (m + 1) → F) ≃ F × (Fin m → F) :=
      ⟨fun a ↦ (a 0, Fin.tail a), fun p ↦ Fin.cons p.1 p.2,
        fun a ↦ Fin.cons_self_tail a, fun p ↦ by simp⟩
    have heval_cons : ∀ (x : F) (a' : Fin m → F),
        MvPolynomial.eval (Fin.cons x a') P =
          (Q.map (MvPolynomial.eval a')).eval x := by
      intro x a'
      have hgen : ∀ R : MvPolynomial (Fin (m + 1)) F,
          MvPolynomial.eval (Fin.cons x a') R =
            ((MvPolynomial.finSuccEquiv F m R).map (MvPolynomial.eval a')).eval x := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp [MvPolynomial.finSuccEquiv_apply]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          induction i using Fin.cases with
          | zero => simp [MvPolynomial.finSuccEquiv_X_zero, hp]
          | succ j => simp [MvPolynomial.finSuccEquiv_X_succ, hp]
      exact hgen P
    let rootsAll := Finset.univ.filter fun a : Fin (m + 1) → F ↦ MvPolynomial.eval a P = 0
    let rootsPairs := Finset.univ.filter fun p : F × (Fin m → F) ↦
      (Q.map (MvPolynomial.eval p.2)).eval p.1 = 0
    have hcard_eq : rootsAll.card = rootsPairs.card := by
      refine Finset.card_bij (fun a _ ↦ eFin a) (fun a ha ↦ ?_)
        (fun a b _ _ h ↦ eFin.injective h) (fun p hp ↦ ?_)
      · simp only [rootsAll, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [rootsPairs, Finset.mem_filter, Finset.mem_univ, true_and, eFin,
          Equiv.coe_fn_mk]
        rw [← heval_cons, Fin.cons_self_tail]
        exact ha
      · refine ⟨eFin.symm p, ?_, eFin.apply_symm_apply p⟩
        simp only [rootsPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [rootsAll, Finset.mem_filter, Finset.mem_univ, true_and, eFin,
          Equiv.coe_fn_symm_mk]
        rw [heval_cons]
        exact hp
    rw [hcard_eq]
    let badA' := Finset.univ.filter fun a' : Fin m → F ↦ MvPolynomial.eval a' L = 0
    let goodA' := Finset.univ.filter fun a' : Fin m → F ↦ MvPolynomial.eval a' L ≠ 0
    have hsplit : rootsPairs.card =
        (rootsPairs.filter fun p ↦ p.2 ∈ badA').card +
        (rootsPairs.filter fun p ↦ p.2 ∈ goodA').card := by
      rw [← Finset.card_filter_add_card_filter_not (s := rootsPairs) (p := fun p ↦ p.2 ∈ badA')]
      congr 2
      ext p
      simp [badA', goodA']
    have hbad : (rootsPairs.filter fun p ↦ p.2 ∈ badA').card ≤
        L.totalDegree * Fintype.card F ^ m := by
      have hsub : rootsPairs.filter (fun p ↦ p.2 ∈ badA') ⊆
          (Finset.univ : Finset F) ×ˢ badA' := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2
      calc (rootsPairs.filter fun p ↦ p.2 ∈ badA').card
          ≤ ((Finset.univ : Finset F) ×ˢ badA').card := Finset.card_le_card hsub
        _ = Fintype.card F * badA'.card := by rw [Finset.card_product, Finset.card_univ]
        _ ≤ Fintype.card F * (L.totalDegree * Fintype.card F ^ (m - 1)) :=
            Nat.mul_le_mul_left _ (ih L hL_ne L.totalDegree le_rfl)
        _ = L.totalDegree * (Fintype.card F * Fintype.card F ^ (m - 1)) := by ring
        _ = L.totalDegree * Fintype.card F ^ m := by
            rw [← pow_succ', show m - 1 + 1 = m by omega]
    have hgood : (rootsPairs.filter fun p ↦ p.2 ∈ goodA').card ≤ r * Fintype.card F ^ m := by
      have hbij : (rootsPairs.filter fun p ↦ p.2 ∈ goodA').card =
          ∑ a' ∈ goodA', (Finset.univ.filter fun x : F ↦
            (Q.map (MvPolynomial.eval a')).eval x = 0).card := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := rootsPairs.filter fun p ↦ p.2 ∈ goodA') (t := goodA')
          (g := fun p ↦ p.2) (f := fun _ ↦ (1 : ℕ))
          (fun p hp ↦ (Finset.mem_filter.mp hp).2)
        rw [Finset.card_eq_sum_ones, ← hfib]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rootsPairs] at hp ⊢
          rw [← hp.2]
          exact hp.1.1
        · simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨(x, a'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ‹a' ∈ goodA'›⟩, rfl⟩, rfl⟩
      rw [hbij]
      calc ∑ a' ∈ goodA', (Finset.univ.filter fun x : F ↦
              (Q.map (MvPolynomial.eval a')).eval x = 0).card
          ≤ ∑ _a' ∈ goodA', r := by
            refine Finset.sum_le_sum fun a' ha' ↦ ?_
            simp only [goodA', Finset.mem_filter, Finset.mem_univ, true_and] at ha'
            let pa' := Q.map (MvPolynomial.eval a')
            have hpa'_coeff : pa'.coeff r ≠ 0 := by
              rw [Polynomial.coeff_map]
              exact ha'
            have hpa'_ne : pa' ≠ 0 := fun h ↦ hpa'_coeff (by simp [h])
            have hpa'_deg : pa'.natDegree ≤ r := Polynomial.natDegree_map_le
            have hsub_roots : (Finset.univ.filter fun x : F ↦ pa'.eval x = 0).card ≤
                pa'.roots.toFinset.card := by
              refine Finset.card_le_card_of_injOn id (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpa'_ne,
                Polynomial.IsRoot.def]
              exact hx
            exact hsub_roots.trans ((Multiset.toFinset_card_le _).trans
              ((Polynomial.card_roots' pa').trans hpa'_deg))
        _ = goodA'.card * r := by simp
        _ ≤ (Finset.univ : Finset (Fin m → F)).card * r :=
            Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = r * Fintype.card F ^ m := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm]
    calc rootsPairs.card
        = (rootsPairs.filter fun p ↦ p.2 ∈ badA').card +
          (rootsPairs.filter fun p ↦ p.2 ∈ goodA').card := hsplit
      _ ≤ L.totalDegree * Fintype.card F ^ m + r * Fintype.card F ^ m :=
          Nat.add_le_add hbad hgood
      _ = (r + L.totalDegree) * Fintype.card F ^ m := by ring
      _ ≤ d * Fintype.card F ^ m := Nat.mul_le_mul_right _ hdeg_sum
      _ = d * Fintype.card F ^ (m + 1 - 1) := by simp

/-! ### Existence of Evaluation Points (Proposition 3.11 / `prop:existance-first-cond`) -/

private lemma totalDegree_finset_prod_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)

private lemma totalDegree_map_le' {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

open Classical in
/-- **Proposition 3.11** (`prop:existance-first-cond`, quantitative counting form): For `k ≥ 2`,
`2k - 1 ≤ n`, and any finite field `F` with `|F| ≥ 200 * C(n, 2k - 1)^2 * (2k - 1)! * k * (k - 1)`,
at least `99%` of vectors `α : Fin n → F` are injective and satisfy `det(V_{I,J}(α)) ≠ 0` for all
`(I, J)` of length `2k - 1` containing at most `k` minimal equal sub-pairs. -/
theorem prop_existence_first_cond_count {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k - 1 ≤ n)
    (hq : 200 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) ≤
      Fintype.card F) :
    99 * Fintype.card F ^ n ≤ 100 * (Finset.univ.filter fun α : Fin n → F ↦
      Function.Injective α ∧ ∀ I J : DistinctSeq n (2 * k - 1),
        (minEqualSubpairs I J).card ≤ k → (vMatrix α k I J).det ≠ 0).card := by
  classical
  let goodPairs := Finset.univ.filter
    fun ij : DistinctSeq n (2 * k - 1) × DistinctSeq n (2 * k - 1) ↦
      StrictMono ij.1 ∧ (minEqualSubpairs ij.1 ij.2).card ≤ k
  let vand : MvPolynomial (Fin n) F :=
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (X p.1 - X p.2)
  let detPoly : DistinctSeq n (2 * k - 1) × DistinctSeq n (2 * k - 1) → MvPolynomial (Fin n) F :=
    fun ij ↦ MvPolynomial.map (Int.castRingHom F)
      (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k ij.1 ij.2).det
  let bigPoly : MvPolynomial (Fin n) F := vand * ∏ ij ∈ goodPairs, detPoly ij
  have hvand_ne : vand ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun i : Fin n ↦ if i = p.1 then (1 : F) else 0)) h0
    simp [hp.ne.symm] at hev
  have hdet_ne : ∀ ij ∈ goodPairs, detPoly ij ≠ 0 := by
    intro ij hij
    simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    obtain ⟨μ, _, _, hμ⟩ := prop_formal_det_1 (by omega : 1 ≤ k) ij.1 ij.2 hij.2
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff μ) h0
    simp only [detPoly, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc
    rcases hμ with h1 | hm1
    · rw [h1] at hc; simp at hc
    · rw [hm1] at hc; simp at hc
  have hbig_ne : bigPoly ≠ 0 :=
    mul_ne_zero hvand_ne ((Finset.prod_ne_zero_iff).mpr hdet_ne)
  -- Upper bound `bigPoly.totalDegree`
  have hvand_deg : vand.totalDegree ≤ Nat.choose n 2 := by
    have hcard : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = Nat.choose n 2 := by
      have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun s hs ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h12 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← h]; simp
          have h22 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h12 h22
          rcases h12 with h1 | h1 <;> rcases h22 with h2 | h2
          · exfalso; exact hp₁.ne (h1.trans h2.symm)
          · exact Prod.ext h1 h2
          · exfalso
            have hlt : p₁.1 < p₁.1 := by
              calc p₁.1 < p₁.2 := hp₁
                _ = p₂.1 := h2
                _ < p₂.2 := hp₂
                _ = p₁.1 := h1.symm
            exact lt_irrefl _ hlt
          · exfalso; exact hp₁.ne (h1.trans h2.symm)
        · rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact False.elim (hab rfl)
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc vand.totalDegree
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            (X p.1 - X p.2 : MvPolynomial (Fin n) F).totalDegree :=
          totalDegree_finset_prod_le _ _
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), 1 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
            simp [MvPolynomial.totalDegree_X]
      _ = Nat.choose n 2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have hdet_deg : ∀ ij : DistinctSeq n (2 * k - 1) × DistinctSeq n (2 * k - 1),
      (detPoly ij).totalDegree ≤ k * (k - 1) := by
    intro ij
    have hsub : (detPoly ij).totalDegree ≤
        ((vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k ij.1 ij.2).det).totalDegree :=
      totalDegree_map_le' _ _
    refine hsub.trans ?_
    rw [Matrix.det_apply']
    refine (totalDegree_finset_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro σ _
    let Xint : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    have hsmul_le : (↑↑(Equiv.Perm.sign σ) *
        ∏ c : Fin (2 * k - 1), vMatrix Xint k ij.1 ij.2 (σ c) c).totalDegree ≤
        (∏ c : Fin (2 * k - 1), vMatrix Xint k ij.1 ij.2 (σ c) c).totalDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, MvPolynomial.totalDegree_neg]
    refine hsmul_le.trans ((totalDegree_finset_prod_le _ _).trans ?_)
    have hsum_deg : ∑ c : Fin (2 * k - 1),
        (vMatrix Xint k ij.1 ij.2 (σ c) c).totalDegree = k * (k - 1) := by
      have hterm : ∀ c : Fin (2 * k - 1),
          (vMatrix Xint k ij.1 ij.2 (σ c) c).totalDegree =
            if c.1 = 0 then 0 else if c.1 < k then c.1 else c.1 - k + 1 := by
        intro c
        simp only [vMatrix]
        split_ifs with h0 hlt
        · simp
        · simp [Xint, MvPolynomial.totalDegree_X_pow]
        · simp [Xint, MvPolynomial.totalDegree_X_pow]
      simp_rw [hterm]
      have hlen1 : (2 * k - 2) + 1 = 2 * k - 1 := by omega
      let eCast : Fin ((2 * k - 2) + 1) ≃ Fin (2 * k - 1) :=
        (Fin.castOrderIso hlen1).toEquiv
      rw [← Equiv.sum_comp eCast, Fin.sum_univ_succAbove _ 0]
      have h0 : (if (eCast 0).1 = 0 then 0 else if (eCast 0).1 < k then (eCast 0).1
          else (eCast 0).1 - k + 1) = 0 := rfl
      rw [h0, zero_add]
      have heq_len : 2 * k - 2 = (k - 1) + (k - 1) := by omega
      let e : Fin (2 * k - 2) ≃ Fin (k - 1) ⊕ Fin (k - 1) :=
        (Fin.castOrderIso heq_len).toEquiv.trans finSumFinEquiv.symm
      rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
      have h1 : ∀ j : Fin (k - 1),
          (if (eCast (e.symm (Sum.inl j)).succ).1 = 0 then 0
            else if (eCast (e.symm (Sum.inl j)).succ).1 < k
              then (eCast (e.symm (Sum.inl j)).succ).1
              else (eCast (e.symm (Sum.inl j)).succ).1 - k + 1) =
            j.1 + 1 := by
        intro j
        have hv : (eCast (e.symm (Sum.inl j)).succ).1 = j.1 + 1 := by
          simp [eCast, e]
        have hlt : j.1 + 1 < k := by have := j.isLt; omega
        rw [hv]
        split_ifs <;> omega
      have h2 : ∀ j : Fin (k - 1),
          (if (eCast (e.symm (Sum.inr j)).succ).1 = 0 then 0
            else if (eCast (e.symm (Sum.inr j)).succ).1 < k
              then (eCast (e.symm (Sum.inr j)).succ).1
              else (eCast (e.symm (Sum.inr j)).succ).1 - k + 1) =
            j.1 + 1 := by
        intro j
        have hv : (eCast (e.symm (Sum.inr j)).succ).1 = k + j.1 := by
          simp [eCast, e]; omega
        have hne0 : k + j.1 ≠ 0 := by omega
        have hnlt : ¬ (k + j.1 < k) := by omega
        rw [hv]
        split_ifs <;> omega
      have hsums : (∑ x : Fin (k - 1),
          (if (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inl x)))).1 = 0 then 0
            else if (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inl x)))).1 < k
              then (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inl x)))).1
              else
                (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inl x)))).1 - k + 1)) +
          (∑ x : Fin (k - 1),
          (if (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inr x)))).1 = 0 then 0
            else if (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inr x)))).1 < k
              then (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inr x)))).1
              else
                (eCast ((0 : Fin ((2 * k - 2) + 1)).succAbove (e.symm (Sum.inr x)))).1 - k + 1)) =
          (∑ j : Fin (k - 1), (j.1 + 1)) + ∑ j : Fin (k - 1), (j.1 + 1) := by
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by convert h1 j <;> simp
        · exact Finset.sum_congr rfl fun j _ ↦ by convert h2 j <;> simp
      rw [hsums]
      have hsum_id : 2 * ∑ j : Fin (k - 1), (j.1 + 1) = k * (k - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) (k - 1)]
        have hgauss := Finset.sum_range_id_mul_two k
        have hshift : ∑ i ∈ Finset.range (k - 1), (i + 1) = ∑ i ∈ Finset.range k, i := by
          rw [show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega,
            Finset.sum_range_succ']
          simp
        rw [hshift]
        linarith
      omega
    exact le_of_eq hsum_deg
  have hgood_card :
      goodPairs.card ≤ (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) := by
    have hsub : goodPairs ⊆
        (Finset.univ.filter fun I : DistinctSeq n (2 * k - 1) ↦ StrictMono I) ×ˢ
        (Finset.univ : Finset (DistinctSeq n (2 * k - 1))) := by
      intro ij hij
      simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hij.1, trivial⟩
    have hcard_I : (Finset.univ.filter fun I : DistinctSeq n (2 * k - 1) ↦ StrictMono I).card =
        Nat.choose n (2 * k - 1) := by
      rw [show Nat.choose n (2 * k - 1) =
        (Finset.powersetCard (2 * k - 1) (Finset.univ : Finset (Fin n))).card by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
      refine Finset.card_bij (fun I _ ↦ Finset.univ.image I) (fun I _ ↦ ?_)
        (fun I₁ hI₁ I₂ hI₂ h ↦ ?_) (fun s hs ↦ ?_)
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI₁ hI₂
        let o₁ : Fin (2 * k - 1) ↪o Fin n := OrderEmbedding.ofStrictMono I₁ hI₁
        let o₂ : Fin (2 * k - 1) ↪o Fin n := OrderEmbedding.ofStrictMono I₂ hI₂
        have hc : (Finset.univ.image I₁).card = 2 * k - 1 := by
          rw [Finset.card_image_of_injective _ I₁.injective, Finset.card_univ, Fintype.card_fin]
        have ho₁ : (Finset.univ.image I₁).orderEmbOfFin hc = o₁ :=
          RelEmbedding.ext fun r ↦ (congrFun (Finset.orderEmbOfFin_unique (f := o₁) hc (fun s ↦
            Finset.mem_image_of_mem I₁ (Finset.mem_univ s)) o₁.strictMono) r).symm
        have ho₂ : (Finset.univ.image I₁).orderEmbOfFin hc = o₂ :=
          RelEmbedding.ext fun r ↦ (congrFun (Finset.orderEmbOfFin_unique (f := o₂) hc (fun s ↦ by
            rw [h]; exact Finset.mem_image_of_mem I₂ (Finset.mem_univ s)) o₂.strictMono) r).symm
        ext r
        have ho_eq : o₁ r = o₂ r :=
          congrArg (fun f : Fin (2 * k - 1) ↪o Fin n ↦ f r) (ho₁.symm.trans ho₂)
        exact congrArg Fin.val ho_eq
      · rw [Finset.mem_powersetCard] at hs
        refine ⟨(s.orderEmbOfFin hs.2).toEmbedding,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (s.orderEmbOfFin hs.2).strictMono⟩, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ s.orderEmbOfFin_mem hs.2 r, fun hx ↦ by
          have hr := Finset.orderEmbOfFin_mem (s := s) hs.2
          have hmem : x ∈ Set.range (s.orderEmbOfFin hs.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          exact hmem⟩
    have hcard_J : (Finset.univ : Finset (DistinctSeq n (2 * k - 1))).card ≤
        Nat.choose n (2 * k - 1) * Nat.factorial (2 * k - 1) := by
      have hsort : ∀ J : DistinctSeq n (2 * k - 1),
          ∃ I : DistinctSeq n (2 * k - 1), StrictMono I ∧
            ∃ π : Equiv.Perm (Fin (2 * k - 1)), π.toEmbedding.trans I = J := by
        intro J
        let S_J := Finset.univ.image J
        have hS_J : S_J.card = 2 * k - 1 := by
          rw [Finset.card_image_of_injective _ J.injective, Finset.card_univ, Fintype.card_fin]
        let embJ := S_J.orderEmbOfFin hS_J
        let eJ : Fin (2 * k - 1) ≃ S_J := Equiv.ofBijective
          (fun r ↦ ⟨J r, Finset.mem_image_of_mem J (Finset.mem_univ r)⟩)
          ⟨fun a b h ↦ J.injective (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨r, rfl⟩⟩
        let eEmb : Fin (2 * k - 1) ≃ S_J := Equiv.ofBijective
          (fun r ↦ ⟨embJ r, S_J.orderEmbOfFin_mem hS_J r⟩)
          ⟨fun a b h ↦ embJ.injective (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
            have hmem : x ∈ Set.range embJ := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨r, hr⟩ := hmem
            exact ⟨r, Subtype.ext hr⟩⟩
        refine ⟨embJ.toEmbedding, embJ.strictMono, eJ.trans eEmb.symm, ?_⟩
        ext r
        exact congrArg Fin.val (congrArg Subtype.val (eEmb.apply_symm_apply (eJ r)))
      let mapJ : DistinctSeq n (2 * k - 1) →
          {I : DistinctSeq n (2 * k - 1) // StrictMono I} × Equiv.Perm (Fin (2 * k - 1)) :=
        fun J ↦ ⟨⟨(hsort J).choose, (hsort J).choose_spec.1⟩, (hsort J).choose_spec.2.choose⟩
      have hmapJ_inj : Function.Injective mapJ := by
        intro J₁ J₂ hab
        have h1 : (hsort J₁).choose = (hsort J₂).choose :=
          congrArg Subtype.val (congrArg Prod.fst hab)
        have h2 : (hsort J₁).choose_spec.2.choose = (hsort J₂).choose_spec.2.choose :=
          congrArg Prod.snd hab
        have heq₁ := (hsort J₁).choose_spec.2.choose_spec
        have heq₂ := (hsort J₂).choose_spec.2.choose_spec
        calc J₁ = (hsort J₁).choose_spec.2.choose.toEmbedding.trans (hsort J₁).choose := heq₁.symm
          _ = (hsort J₂).choose_spec.2.choose.toEmbedding.trans (hsort J₂).choose :=
              congrArg₂ (fun π I ↦ π.toEmbedding.trans I) h2 h1
          _ = J₂ := heq₂
      calc (Finset.univ : Finset (DistinctSeq n (2 * k - 1))).card
          = Fintype.card (DistinctSeq n (2 * k - 1)) := Finset.card_univ
        _ ≤ Fintype.card ({I : DistinctSeq n (2 * k - 1) // StrictMono I} ×
            Equiv.Perm (Fin (2 * k - 1))) := Fintype.card_le_of_injective mapJ hmapJ_inj
        _ = Fintype.card {I : DistinctSeq n (2 * k - 1) // StrictMono I} *
            Fintype.card (Equiv.Perm (Fin (2 * k - 1))) := Fintype.card_prod _ _
        _ = (Finset.univ.filter fun I : DistinctSeq n (2 * k - 1) ↦ StrictMono I).card *
            Nat.factorial (2 * k - 1) := by
            rw [Fintype.card_subtype, Fintype.card_perm, Fintype.card_fin]
        _ = Nat.choose n (2 * k - 1) * Nat.factorial (2 * k - 1) := by rw [hcard_I]
    calc goodPairs.card
        ≤ ((Finset.univ.filter fun I : DistinctSeq n (2 * k - 1) ↦ StrictMono I) ×ˢ
            (Finset.univ : Finset (DistinctSeq n (2 * k - 1)))).card := Finset.card_le_card hsub
      _ ≤ Nat.choose n (2 * k - 1) * (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k - 1)) := by
          rw [Finset.card_product, hcard_I]
          exact Nat.mul_le_mul_left _ hcard_J
      _ = (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) := by ring
  have hbig_deg : bigPoly.totalDegree ≤
      2 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) := by
    have hchoose_ge : Nat.choose n 2 ≤
        (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) := by
      have hdesc : Nat.choose n 2 ≤ Nat.descFactorial n (2 * k - 1) := by
        calc Nat.choose n 2
            ≤ Nat.choose n 2 * Nat.factorial 2 := Nat.le_mul_of_pos_right _ (by decide)
          _ = Nat.descFactorial n 2 := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ Nat.descFactorial n (2 * k - 1) := by
              have hstep : ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ n →
                  Nat.descFactorial n a ≤ Nat.descFactorial n b := by
                intro a b _ hab hbn
                induction b, hab using Nat.le_induction with
                | base => exact le_rfl
                | succ b _ ih =>
                  rw [Nat.descFactorial_succ]
                  exact (ih (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
              exact hstep 2 (2 * k - 1) le_rfl (by omega) hkn
      have hdesc_eq : Nat.descFactorial n (2 * k - 1) =
          Nat.choose n (2 * k - 1) * Nat.factorial (2 * k - 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      rw [hdesc_eq] at hdesc
      have hpos1 : 1 ≤ Nat.choose n (2 * k - 1) := Nat.choose_pos hkn
      have hpos2 : 1 ≤ k * (k - 1) := Nat.mul_pos (by omega) (by omega)
      calc Nat.choose n 2 ≤ Nat.choose n (2 * k - 1) * Nat.factorial (2 * k - 1) := hdesc
        _ ≤ (Nat.choose n (2 * k - 1) * Nat.choose n (2 * k - 1)) * Nat.factorial (2 * k - 1) *
            (k * (k - 1)) := by
            nlinarith [Nat.factorial_pos (2 * k - 1)]
        _ = (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) := by ring
    calc bigPoly.totalDegree
        ≤ vand.totalDegree + (∏ ij ∈ goodPairs, detPoly ij).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ Nat.choose n 2 + ∑ ij ∈ goodPairs, (detPoly ij).totalDegree :=
          Nat.add_le_add hvand_deg (totalDegree_finset_prod_le _ _)
      _ ≤ Nat.choose n 2 + goodPairs.card * (k * (k - 1)) := by
          refine Nat.add_le_add_left ?_ _
          calc ∑ ij ∈ goodPairs, (detPoly ij).totalDegree
              ≤ ∑ _ij ∈ goodPairs, (k * (k - 1)) := Finset.sum_le_sum fun ij _ ↦ hdet_deg ij
            _ = goodPairs.card * (k * (k - 1)) := by simp
      _ ≤ (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) +
          (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) := by
          refine Nat.add_le_add hchoose_ge ?_
          rw [mul_assoc]
          exact Nat.mul_le_mul_right _ hgood_card
      _ = 2 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) := by ring
  have hroots := sz_lemma (by omega : 1 ≤ n) bigPoly hbig_ne bigPoly.totalDegree le_rfl
  have hbad_bound : 100 * (Finset.univ.filter fun a : Fin n → F ↦
      MvPolynomial.eval a bigPoly = 0).card ≤ Fintype.card F ^ n := by
    have h100_deg : 100 * bigPoly.totalDegree ≤ Fintype.card F := by
      calc 100 * bigPoly.totalDegree
          ≤ 100 * (2 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) *
              k * (k - 1)) := Nat.mul_le_mul_left 100 hbig_deg
        _ = 200 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) := by
            ring
        _ ≤ Fintype.card F := hq
    calc 100 * (Finset.univ.filter fun a : Fin n → F ↦ MvPolynomial.eval a bigPoly = 0).card
        ≤ 100 * (bigPoly.totalDegree * Fintype.card F ^ (n - 1)) :=
          Nat.mul_le_mul_left 100 hroots
      _ = (100 * bigPoly.totalDegree) * Fintype.card F ^ (n - 1) := by ring
      _ ≤ Fintype.card F * Fintype.card F ^ (n - 1) :=
          Nat.mul_le_mul_right _ h100_deg
      _ = Fintype.card F ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hsub_good : Finset.univ.filter (fun a : Fin n → F ↦ MvPolynomial.eval a bigPoly ≠ 0) ⊆
      Finset.univ.filter (fun α : Fin n → F ↦ Function.Injective α ∧
        ∀ I J : DistinctSeq n (2 * k - 1),
          (minEqualSubpairs I J).card ≤ k → (vMatrix α k I J).det ≠ 0) := by
    intro a ha_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem ⊢
    have ha_vand : MvPolynomial.eval a vand ≠ 0 := by
      intro h0
      apply ha_mem
      simp [bigPoly, map_mul, h0]
    have ha_inj : Function.Injective a := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (x, y) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have h0 : MvPolynomial.eval a vand = 0 := by
          simp only [vand, map_prod]
          exact Finset.prod_eq_zero hp (by simp [hxy])
        exact ha_vand h0
      · have hp : (y, x) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have h0 : MvPolynomial.eval a vand = 0 := by
          simp only [vand, map_prod]
          exact Finset.prod_eq_zero hp (by simp [hxy])
        exact ha_vand h0
    refine ⟨ha_inj, fun I J hmin ↦ ?_⟩
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (2 * k - 1)), StrictMono (I ∘ π) := by
      let S_I := Finset.univ.image I
      have hS_I : S_I.card = 2 * k - 1 := by
        rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]
      let embI := S_I.orderEmbOfFin hS_I
      let eI : Fin (2 * k - 1) ≃ S_I := Equiv.ofBijective
        (fun r ↦ ⟨I r, Finset.mem_image_of_mem I (Finset.mem_univ r)⟩)
        ⟨fun x y h ↦ I.injective (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨r, rfl⟩⟩
      let eEmb : Fin (2 * k - 1) ≃ S_I := Equiv.ofBijective
        (fun r ↦ ⟨embI r, S_I.orderEmbOfFin_mem hS_I r⟩)
        ⟨fun x y h ↦ embI.injective (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
          have hmem : x ∈ Set.range embI := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨r, hr⟩ := hmem
          exact ⟨r, Subtype.ext hr⟩⟩
      refine ⟨eEmb.trans eI.symm, fun x y hxy ↦ ?_⟩
      have hcomp : ∀ r, (I ∘ (eEmb.trans eI.symm)) r = embI r := by
        intro r
        exact congrArg Subtype.val (eI.apply_symm_apply (eEmb r))
      rw [hcomp x, hcomp y]
      exact embI.strictMono hxy
    let I' : DistinctSeq n (2 * k - 1) := π.toEmbedding.trans I
    let J' : DistinctSeq n (2 * k - 1) := π.toEmbedding.trans J
    have hmin' : (minEqualSubpairs I' J').card ≤ k := by
      have heq_iff : ∀ (S : Finset (Fin (2 * k - 1))),
          IsEqualSubpair I' J' S ↔ IsEqualSubpair I J (S.image π) := by
        intro S
        have hI'_img : S.image I' = (S.image π).image I := by ext x; simp [I']
        have hJ'_img : S.image J' = (S.image π).image J := by ext x; simp [J']
        constructor <;> rintro ⟨hne, himg⟩
        · refine ⟨hne.image π, ?_⟩
          rw [← hI'_img, ← hJ'_img]
          exact himg
        · refine ⟨?_, ?_⟩
          · obtain ⟨x, hx⟩ := hne
            obtain ⟨r, hr, _⟩ := Finset.mem_image.mp hx
            exact ⟨r, hr⟩
          · rw [hI'_img, hJ'_img]
            exact himg
      have hbij : (minEqualSubpairs I' J').card = (minEqualSubpairs I J).card := by
        refine Finset.card_bij (fun S _ ↦ S.image π) (fun S hS ↦ ?_)
          (fun S₁ _ S₂ _ h ↦ Finset.image_injective π.injective h) (fun T hT ↦ ?_)
        · simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          refine ⟨(heq_iff S).mp hS.1, fun U hU hU_eq ↦ ?_⟩
          let U' := U.image π.symm
          have hU'_img : U'.image π = U := by
            ext x
            simp only [U', Finset.mem_image]
            exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
              fun hx ↦ ⟨π.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
          have hU'_ssub : U' ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            constructor
            · intro r hr
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
              have hxS : x ∈ S.image π := hU.subset hx
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hxS
              simpa using hs
            · intro heq
              apply hU.ne
              rw [← hU'_img, heq]
          exact hS.2 U' hU'_ssub ((heq_iff U').mpr (by rwa [hU'_img]))
        · simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hT
          let S := T.image π.symm
          have hS_img : S.image π = T := by
            ext x
            simp only [S, Finset.mem_image]
            exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
              fun hx ↦ ⟨π.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hS_img⟩
          refine ⟨(heq_iff S).mpr (by rw [hS_img]; exact hT.1), fun U hU hU_eq ↦ ?_⟩
          have hU_ssub : U.image π ⊂ T := by
            rw [← hS_img, Finset.ssubset_iff_subset_ne]
            exact ⟨Finset.image_subset_image hU.subset,
              fun heq ↦ hU.ne (Finset.image_injective π.injective heq)⟩
          exact hT.2 (U.image π) hU_ssub ((heq_iff U).mp hU_eq)
      omega
    have hij_good : (I', J') ∈ goodPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ, hmin'⟩
    have hdet_good : MvPolynomial.eval a (detPoly (I', J')) ≠ 0 := by
      intro h0
      apply ha_mem
      simp only [bigPoly, map_mul, map_prod]
      rw [Finset.prod_eq_zero hij_good h0, mul_zero]
    have hdet_eval : MvPolynomial.eval a (detPoly (I', J')) = (vMatrix a k I' J').det := by
      simp only [detPoly]
      rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
      congr 1
      ext r c
      change MvPolynomial.eval₂ (Int.castRingHom F) a (vMatrix MvPolynomial.X k I' J' r c) =
        vMatrix a k I' J' r c
      dsimp only [vMatrix]
      split_ifs <;> simp
    rw [hdet_eval] at hdet_good
    have hdet_perm : (vMatrix a k I' J').det = (Equiv.Perm.sign π : ℤ) • (vMatrix a k I J).det := by
      have hmat : vMatrix a k I' J' = (vMatrix a k I J).submatrix π id := by
        ext r c; rfl
      rw [hmat, ← Matrix.det_transpose ((vMatrix a k I J).submatrix π id),
        Matrix.transpose_submatrix, Matrix.det_permute', Matrix.det_transpose]
      simp
    rw [hdet_perm] at hdet_good
    intro h0
    apply hdet_good
    simp [h0]
  have hpart : (Finset.univ.filter fun a : Fin n → F ↦ MvPolynomial.eval a bigPoly = 0).card +
      (Finset.univ.filter fun a : Fin n → F ↦ MvPolynomial.eval a bigPoly ≠ 0).card =
      Fintype.card F ^ n := by
    have hdiff : Finset.univ \ (Finset.univ.filter fun a : Fin n → F ↦
        MvPolynomial.eval a bigPoly = 0) =
        Finset.univ.filter fun a : Fin n → F ↦ MvPolynomial.eval a bigPoly ≠ 0 := by
      ext a; simp
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.filter fun a : Fin n → F ↦
        MvPolynomial.eval a bigPoly = 0))
    rw [hdiff, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    omega
  have hle_good := Finset.card_le_card hsub_good
  omega

/-- **Proposition 3.11** (`prop:existance-first-cond`): For `k ≥ 2`, `2k - 1 ≤ n`, and any
finite field `F` with `|F| ≥ 200 * C(n, 2k - 1)^2 * (2k - 1)! * k * (k - 1)`, there exist
pairwise distinct evaluation points `α : Fin n ↪ F` such that `det(V_{I,J}(α)) ≠ 0` for all
`(I, J)` of length `2k - 1` containing at most `k` minimal equal sub-pairs. -/
theorem prop_existence_first_cond {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k - 1 ≤ n)
    (hq : 200 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) ≤
      Fintype.card F) :
    ∃ α : Fin n ↪ F, ∀ I J : DistinctSeq n (2 * k - 1),
      (minEqualSubpairs I J).card ≤ k → (vMatrix α k I J).det ≠ 0 := by
  classical
  have hcount := prop_existence_first_cond_count hk hkn hq
  have hpos : 0 < (Finset.univ.filter fun α : Fin n → F ↦
      Function.Injective α ∧ ∀ I J : DistinctSeq n (2 * k - 1),
        (minEqualSubpairs I J).card ≤ k → (vMatrix α k I J).det ≠ 0).card := by
    have hq_pos : 0 < Fintype.card F ^ n := pow_pos Fintype.card_pos n
    omega
  obtain ⟨α, hα⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
  exact ⟨⟨α, hα.1⟩, fun I J hmin ↦ hα.2 I J hmin⟩

end Papers.arxiv_2412_17003
