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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Bertrand
public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Papers.arxiv_2412_17003.RobustnessAndMain

/-!
# Explicit Construction for `k = 2` (Theorem 5.2)

This module formalizes Construction 5.1 (`const:explicit-n-2`) and Theorem 5.2 (`thm:cnst-k-2`)
of Con (arXiv:2412.17003v3): over a field extension `E / F` where `char F ≠ 2` and `1, γ, γ^2`
are `F`-linearly independent, setting `α_i = δ_i + δ_i^2 γ` for distinct `δ_i ∈ F` yields an
explicit Reed-Solomon code `RS_{n,2}(α)` that is `(n - 3)`-robust against permutations,
insertions, and deletions.
-/

namespace Papers.arxiv_2412_17003

public section

/-- Explicit evaluation vector `α_i = δ_i + δ_i^2 * γ` from Construction 5.1
(`const:explicit-n-2`). -/
@[expose] def explicitAlphaK2 {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (δ : Fin n ↪ F) (γ : E)
    (hγ : ∀ a b c : F,
      algebraMap F E a + algebraMap F E b * γ + algebraMap F E c * γ ^ 2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0) : Fin n ↪ E where
  toFun i := algebraMap F E (δ i) + algebraMap F E (δ i ^ 2) * γ
  inj' i j hij := by
    have h0 : algebraMap F E (δ i - δ j) + algebraMap F E (δ i ^ 2 - δ j ^ 2) * γ +
        algebraMap F E 0 * γ ^ 2 = 0 := by
      simp only [map_sub, map_zero, zero_mul, add_zero]
      have hsub : algebraMap F E (δ i) + algebraMap F E (δ i ^ 2) * γ -
          (algebraMap F E (δ j) + algebraMap F E (δ j ^ 2) * γ) = 0 := sub_eq_zero.mpr hij
      calc algebraMap F E (δ i) - algebraMap F E (δ j) +
            (algebraMap F E (δ i ^ 2) - algebraMap F E (δ j ^ 2)) * γ
          = algebraMap F E (δ i) + algebraMap F E (δ i ^ 2) * γ -
              (algebraMap F E (δ j) + algebraMap F E (δ j ^ 2) * γ) := by ring
        _ = 0 := hsub
    have hlin := (hγ (δ i - δ j) (δ i ^ 2 - δ j ^ 2) 0 h0).1
    exact δ.injective (sub_eq_zero.mp hlin)

/-- **Theorem 5.2** (`thm:cnst-k-2`): Let `F` be a field with `2 ≠ (0 : F)`, `E` an extension
field of `F`, and `γ ∈ E` such that `1, γ, γ^2` are `F`-linearly independent. For any `n ≥ 3`
distinct elements `δ : Fin n ↪ F`, the explicit Reed-Solomon code `RS_{n,2}(α)` with
`α_i = δ_i + δ_i^2 γ` is `(n - 3)`-robust against permutations, insertions, and deletions. -/
theorem thm_cnst_k_2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hchar : (2 : F) ≠ 0) {n : ℕ} (hn : 3 ≤ n) (δ : Fin n ↪ F) (γ : E)
    (hγ : ∀ a b c : F,
      algebraMap F E a + algebraMap F E b * γ + algebraMap F E c * γ ^ 2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0) :
    SubseqRobust (rsCode (explicitAlphaK2 δ γ hγ) 2) (n - 3) := by
  let α := explicitAlphaK2 δ γ hγ
  change SubseqRobust (rsCode α 2) (n - (2 * 2 - 1))
  refine prop_determinant_implies_robustness (k := 2) (by omega) (by omega) α ?_
  intro I J hmin hdet
  let a0 : F := δ (I 0)
  let a1 : F := δ (I 1)
  let a2 : F := δ (I 2)
  let b0 : F := δ (J 0)
  let b1 : F := δ (J 1)
  let b2 : F := δ (J 2)
  have ha01 : a0 ≠ a1 := fun h ↦ absurd (I.injective (δ.injective h)) (by decide)
  have ha02 : a0 ≠ a2 := fun h ↦ absurd (I.injective (δ.injective h)) (by decide)
  have ha12 : a1 ≠ a2 := fun h ↦ absurd (I.injective (δ.injective h)) (by decide)
  have hb01 : b0 ≠ b1 := fun h ↦ absurd (J.injective (δ.injective h)) (by decide)
  let p0 : F := a1 * b2 - a2 * b1 - (a0 * b2 - a2 * b0) + (a0 * b1 - a1 * b0)
  let p1 : F := (a1 * b2 ^ 2 - a2 * b1 ^ 2 - (a0 * b2 ^ 2 - a2 * b0 ^ 2) +
      (a0 * b1 ^ 2 - a1 * b0 ^ 2)) +
    (a1 ^ 2 * b2 - a2 ^ 2 * b1 - (a0 ^ 2 * b2 - a2 ^ 2 * b0) +
      (a0 ^ 2 * b1 - a1 ^ 2 * b0))
  let p2 : F := a1 ^ 2 * b2 ^ 2 - a2 ^ 2 * b1 ^ 2 - (a0 ^ 2 * b2 ^ 2 - a2 ^ 2 * b0 ^ 2) +
    (a0 ^ 2 * b1 ^ 2 - a1 ^ 2 * b0 ^ 2)
  have hdet_decomp : (vMatrix α 2 I J).det =
      algebraMap F E p0 + algebraMap F E p1 * γ + algebraMap F E p2 * γ ^ 2 := by
    rw [Matrix.det_fin_three]
    have hcol0 : ∀ r : Fin 3, vMatrix α 2 I J r 0 = 1 := fun r ↦ by simp [vMatrix]
    have hcol1 : ∀ r : Fin 3, vMatrix α 2 I J r 1 =
        algebraMap F E (δ (I r)) + algebraMap F E (δ (I r) ^ 2) * γ := fun r ↦ by
      simp [vMatrix, α, explicitAlphaK2]
    have hcol2 : ∀ r : Fin 3, vMatrix α 2 I J r 2 =
        algebraMap F E (δ (J r)) + algebraMap F E (δ (J r) ^ 2) * γ := fun r ↦ by
      simp [vMatrix, α, explicitAlphaK2]
    rw [hcol0 0, hcol0 1, hcol0 2, hcol1 0, hcol1 1, hcol1 2, hcol2 0, hcol2 1, hcol2 2]
    simp only [p0, p1, p2, a0, a1, a2, b0, b1, b2, map_add, map_sub, map_mul, map_pow]
    ring
  rw [hdet_decomp] at hdet
  obtain ⟨hp0, hp1, hp2⟩ := hγ p0 p1 p2 hdet
  have ha10_ne : a1 - a0 ≠ 0 := sub_ne_zero.mpr ha01.symm
  let u : F := (b1 - b0) / (a1 - a0)
  let v : F := b0 - u * a0
  have hb0_eq : b0 = u * a0 + v := by simp only [v]; ring
  have hb1_eq : b1 = u * a1 + v := by
    simp only [u, v]
    field_simp [ha10_ne]
    ring
  have hb2_eq : b2 = u * a2 + v := by
    have hp0' : (b1 - b0) * (a2 - a0) = (b2 - b0) * (a1 - a0) := by
      rw [← sub_eq_zero]
      dsimp only [p0] at hp0
      calc (b1 - b0) * (a2 - a0) - (b2 - b0) * (a1 - a0)
          = -(a1 * b2 - a2 * b1 - (a0 * b2 - a2 * b0) + (a0 * b1 - a1 * b0)) := by ring
        _ = 0 := by rw [hp0, neg_zero]
    have hmul_eq : b2 * (a1 - a0) = (u * a2 + v) * (a1 - a0) := by
      simp only [u, v]
      field_simp [ha10_ne]
      calc b2 * (a1 - a0) = (b2 - b0) * (a1 - a0) + b0 * (a1 - a0) := by ring
        _ = (b1 - b0) * (a2 - a0) + b0 * (a1 - a0) := by rw [hp0']
        _ = (b1 - b0) * a2 + ((a1 - a0) * b0 - a0 * (b1 - b0)) := by ring
    exact mul_right_cancel₀ ha10_ne hmul_eq
  have hu_ne : u ≠ 0 := by
    simp only [u]
    exact div_ne_zero (sub_ne_zero.mpr hb01.symm) ha10_ne
  have hvand_ne : (a1 - a0) * (a2 - a0) * (a2 - a1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha10_ne (sub_ne_zero.mpr ha02.symm)) (sub_ne_zero.mpr ha12.symm)
  have hv_eq : v = 0 := by
    have hp2_fac : p2 = -2 * u * v * ((a1 - a0) * (a2 - a0) * (a2 - a1)) := by
      dsimp only [p2]
      rw [hb0_eq, hb1_eq, hb2_eq]
      ring
    rw [hp2_fac] at hp2
    have hmul0 : -2 * u * v = 0 := (mul_eq_zero.mp hp2).resolve_right hvand_ne
    have h2u_ne : -2 * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hchar) hu_ne
    exact (mul_eq_zero.mp hmul0).resolve_left h2u_ne
  have hu_eq : u = 1 := by
    have hp1_fac : p1 = (u ^ 2 - u) * ((a1 - a0) * (a2 - a0) * (a2 - a1)) := by
      dsimp only [p1]
      rw [hb0_eq, hb1_eq, hb2_eq, hv_eq]
      ring
    rw [hp1_fac] at hp1
    have hmul0 : u ^ 2 - u = 0 := (mul_eq_zero.mp hp1).resolve_right hvand_ne
    have hfac : u * (u - 1) = 0 := by rw [← hmul0]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hu_ne)
  have hIJ : I = J := by
    ext r
    have hr : δ (I r) = δ (J r) := by
      fin_cases r
      · change a0 = b0; rw [hb0_eq, hu_eq, hv_eq]; ring
      · change a1 = b1; rw [hb1_eq, hu_eq, hv_eq]; ring
      · change a2 = b2; rw [hb2_eq, hu_eq, hv_eq]; ring
    exact congrArg Fin.val (δ.injective hr)
  have hsingle : ∀ r : Fin 3, ({r} : Finset (Fin 3)) ∈ minEqualSubpairs I J := by
    intro r
    simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨⟨r, Finset.mem_singleton_self r⟩, by simp [hIJ]⟩, fun U hU hU_eq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hU_eq.1
    have hx_eq : x = r := Finset.mem_singleton.mp (hU.subset hx)
    apply hU.ne
    ext y
    exact ⟨fun hy ↦ hU.subset hy, fun hy ↦ by rw [Finset.mem_singleton.mp hy, ← hx_eq]; exact hx⟩
  have hsub : ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) ⊆
      minEqualSubpairs I J := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hsingle 0
    · rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hsingle 1
      · rw [Finset.mem_singleton.mp hS]
        exact hsingle 2
  have hcard3 : ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))).card = 3 := by
    decide
  have h3le : 3 ≤ (minEqualSubpairs I J).card := by
    simpa [hcard3] using Finset.card_le_card hsub
  omega

/-- **Corollary** (`cor:cnst-k-2`): For every `n ≥ 3`, there exists a prime `p ≤ 2 * n` and
a finite field `E = GaloisField p 3` of cardinality `q = p ^ 3 ≤ 8 * n ^ 3` (`q = O(n^3)`)
together with an explicit evaluation vector `α : Fin n ↪ E` yielding a fully anonymous
`(1, 3, n)` ramp secret-sharing scheme over `E`. -/
theorem cor_cnst_k_2 {n : ℕ} (hn : 3 ≤ n) :
    ∃ (E : Type) (_hF : Field E) (_hFin : Fintype E) (_hDec : DecidableEq E)
      (α : Fin n ↪ E),
      Fintype.card E ≤ 8 * n ^ 3 ∧
      (∀ (s : E) {ℓ : ℕ} (_hℓ : ℓ ≤ 1) (I : DistinctSeq n ℓ) (v : Fin ℓ → E),
        (Finset.univ.filter fun c : Fin 1 → E ↦
          (fun j ↦ shamirShare α 2 s c (I j)) = v).card =
            Fintype.card E ^ (1 - ℓ)) ∧
      (∀ {s₁ s₂ : E} {c₁ c₂ : Fin 1 → E} {A B : DistinctSeq n 3},
        (fun j ↦ shamirShare α 2 s₁ c₁ (A j)) =
          (fun j ↦ shamirShare α 2 s₂ c₂ (B j)) →
        s₁ = s₂) := by
  classical
  obtain ⟨p, hp_prime, hn_lt_p, hp_le⟩ := Nat.bertrand n (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hchar : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  let δ : Fin n ↪ ZMod p :=
    { toFun := fun i ↦ ((i.val + 1 : ℕ) : ZMod p)
      inj' := fun i j hij ↦ by
        have hdvd : (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using sub_eq_zero.mpr hij
        have hlt : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) < p := by omega
        have h0 : ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) = 0 :=
          Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hlt)
        exact Fin.ext (by omega) }
  have hδ0 : ∀ i : Fin n, δ i ≠ 0 := fun i h0 ↦ by
    have hdvd : p ∣ i.val + 1 := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
    have hle : p ≤ i.val + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨γ, hγ_prim⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p 3)
  have hfinrank : Module.finrank (ZMod p) (GaloisField p 3) = 3 :=
    GaloisField.finrank p (by decide)
  have hγ_int : IsIntegral (ZMod p) γ := Algebra.IsIntegral.isIntegral γ
  have hdeg_min : (minpoly (ZMod p) γ).natDegree = 3 := by
    have hfr := IntermediateField.adjoin.finrank hγ_int
    have htop : Module.finrank (ZMod p)
        (⊤ : IntermediateField (ZMod p) (GaloisField p 3)) = 3 := by
      let e := IntermediateField.topEquiv (F := ZMod p) (E := GaloisField p 3)
      rw [e.toLinearEquiv.finrank_eq]
      exact hfinrank
    rw [hγ_prim, htop] at hfr
    exact hfr.symm
  have hγ_lin : ∀ a b c : ZMod p,
      algebraMap (ZMod p) (GaloisField p 3) a +
        algebraMap (ZMod p) (GaloisField p 3) b * γ +
        algebraMap (ZMod p) (GaloisField p 3) c * γ ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c heq
    let P : Polynomial (ZMod p) :=
      Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
    have hPeval : Polynomial.aeval γ P = 0 := by
      simpa [P] using heq
    have hdvd : minpoly (ZMod p) γ ∣ P := minpoly.dvd (ZMod p) γ hPeval
    have hP0 : P = 0 := by
      by_contra hne
      have hle_deg : 3 ≤ P.natDegree := by
        rw [← hdeg_min]
        exact Polynomial.natDegree_le_of_dvd hdvd hne
      have hdegP : P.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      omega
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun Q : Polynomial (ZMod p) ↦ Q.coeff 0) hP0
      simpa [P] using this
    · have := congrArg (fun Q : Polynomial (ZMod p) ↦ Q.coeff 1) hP0
      simpa [P] using this
    · have := congrArg (fun Q : Polynomial (ZMod p) ↦ Q.coeff 2) hP0
      simpa [P] using this
  let α := explicitAlphaK2 δ γ hγ_lin
  have hα0 : ∀ i : Fin n, α i ≠ 0 := fun i h0 ↦
    hδ0 i (hγ_lin (δ i) (δ i ^ 2) 0 (by simpa [α, explicitAlphaK2] using h0)).1
  let _instFin : Fintype (GaloisField p 3) := Fintype.ofFinite (GaloisField p 3)
  have hcard_le : Fintype.card (GaloisField p 3) ≤ 8 * n ^ 3 := by
    have hc : Fintype.card (GaloisField p 3) = p ^ 3 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p 3 (by decide)
    rw [hc]
    calc p ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left hp_le 3
      _ = 8 * n ^ 3 := by ring
  refine ⟨GaloisField p 3, inferInstance, inferInstance, inferInstance, α, hcard_le, ?_⟩
  exact cor_ano_sec_ramp (by omega) (by omega) α hα0 (thm_cnst_k_2 hchar hn δ γ hγ_lin)

end

end Papers.arxiv_2412_17003
