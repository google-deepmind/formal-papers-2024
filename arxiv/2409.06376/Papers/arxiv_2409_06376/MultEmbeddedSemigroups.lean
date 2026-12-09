module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Rosales, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A computational approach to the study of finite-complement submonids of an
   affine cone", arXiv:2409.06376, https://arxiv.org/abs/2409.06376. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06376.Prerequisites.Algebra.AffineMonoid.ConeSemigroup.WilfConjectures

/-!
# Section 5: Mult-Embedded $\mathbb{N}^2$-Semigroups and Wilf's Conjectures

This module formalizes Section 5 of Rosales, Tapia-Ramos, and
Vigneron-Tenorio, *A computational approach to the study of finite-complement submonids of an
affine cone* (`arXiv:2409.06376`), proved completely under standard Lean axioms.

## Main declarations

- `multEmbeddedSemigroup`, `IsMultEmbeddedConeSemigroup`, `multEmbeddedSemigroup_one`,
  `isConeSemigroup_multEmbeddedSemigroup`, `multiplicity_multEmbeddedSemigroup`:
  mult-embedded `C`-semigroups `{0, m, ..., (k - 1) • m} ∪ S_{k • m}` and their basic
  properties.
- `erratum_multEmbedded_upperbound_axis`, `remark_nota_cota`, `lemma_multEmbedded_upperboundMSG`:
  counterexample to the literal Section 5 ray-multiplicity upper bound using `mult_i(S)` instead
  of `mult_i(S_{k • m})`, exact degree bound of `Remark nota_cota`, and the sharp repaired
  generator-degree upper bound.
- `multEmbeddedPiece1`, `multEmbeddedPiece2`, `multEmbeddedPiece3`, `multEmbeddedPiece4`,
  `thm_thrmEmbedded_pairwise_disjoint`, `thm_thrmEmbedded_msg`, `thm_thrmEmbedded_embeddingDim`:
  disjoint partition of `msg(S)` and the closed-form embedding dimension formula of Theorem
  `thrmEmbedded`.
- `coro_multEmbedded_wilf`, `example_multEmbedded_4_2`: verification of the Generalized and
  Extended Wilf Conjectures for all mult-embedded `ℕ²`-semigroups ordered by `degLex`, and the
  embedding dimension `209` example at `m = (4, 2)`, `k = 3`.
-/

public section

namespace Papers.arxiv_2409_06376

open ConeSemigroup

/-! ### Mult-embedded `C`-semigroups -/

section MultEmbeddedDefinition

variable {p : ℕ}

/-- The mult-embedded submonoid `S = {0, m, ..., (k - 1) • m} ∪ S_{k • m}` of `C` with
respect to a monomial order `mo`. -/
def multEmbeddedSemigroup (C : AddSubmonoid (Fin p →₀ ℕ)) (mo : MonomialOrder (Fin p))
    (m : Fin p →₀ ℕ) (k : ℕ) : AddSubmonoid (Fin p →₀ ℕ) where
  carrier := {x : Fin p →₀ ℕ |
    x = 0 ∨ (∃ j < k, x = j • m ∧ m ∈ C) ∨ (x ∈ C ∧ mo.toSyn (k • m) ≤ mo.toSyn x)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨j₁, hj₁, rfl, hmC⟩ | ⟨haC, ha_le⟩
    · simpa using hb
    · rcases hb with rfl | ⟨j₂, hj₂, rfl, _⟩ | ⟨hbC, hb_le⟩
      · rw [add_zero]; exact Or.inr (Or.inl ⟨j₁, hj₁, rfl, hmC⟩)
      · rw [← add_nsmul]
        by_cases hj : j₁ + j₂ < k
        · exact Or.inr (Or.inl ⟨j₁ + j₂, hj, rfl, hmC⟩)
        · refine Or.inr (Or.inr ⟨nsmul_mem hmC (j₁ + j₂), mo.toSyn_monotone fun i ↦ ?_⟩)
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact Nat.mul_le_mul_right (m i) (Nat.le_of_not_lt hj)
      · refine Or.inr (Or.inr ⟨C.add_mem (nsmul_mem hmC j₁) hbC, ?_⟩)
        rw [map_add, add_comm]
        exact le_add_of_le_of_nonneg hb_le (mo.zero_le _)
    · rcases hb with rfl | ⟨j₂, _, rfl, hmC⟩ | ⟨hbC, _⟩
      · rw [add_zero]; exact Or.inr (Or.inr ⟨haC, ha_le⟩)
      · refine Or.inr (Or.inr ⟨C.add_mem haC (nsmul_mem hmC j₂), ?_⟩)
        rw [map_add]
        exact le_add_of_le_of_nonneg ha_le (mo.zero_le _)
      · refine Or.inr (Or.inr ⟨C.add_mem haC hbC, ?_⟩)
        rw [map_add]
        exact le_add_of_le_of_nonneg ha_le (mo.zero_le _)

/-- Explicit carrier unfolding of `multEmbeddedSemigroup`. -/
theorem multEmbeddedSemigroup_def (C : AddSubmonoid (Fin p →₀ ℕ)) (mo : MonomialOrder (Fin p))
    (m : Fin p →₀ ℕ) (k : ℕ) :
    (multEmbeddedSemigroup C mo m k : Set (Fin p →₀ ℕ)) =
      {x : Fin p →₀ ℕ |
        x = 0 ∨ (∃ j < k, x = j • m ∧ m ∈ C) ∨ (x ∈ C ∧ mo.toSyn (k • m) ≤ mo.toSyn x)} := by
  rfl

/-- Membership characterization for `multEmbeddedSemigroup`. -/
@[simp]
theorem mem_multEmbeddedSemigroup {C : AddSubmonoid (Fin p →₀ ℕ)} {mo : MonomialOrder (Fin p)}
    {m : Fin p →₀ ℕ} {k : ℕ} {x : Fin p →₀ ℕ} :
    x ∈ multEmbeddedSemigroup C mo m k ↔
      x = 0 ∨ (∃ j < k, x = j • m ∧ m ∈ C) ∨ (x ∈ C ∧ mo.toSyn (k • m) ≤ mo.toSyn x) := by
  rfl

/-- Simplified membership characterization for `multEmbeddedSemigroup` when `m ∈ C` and
`0 < k`. -/
theorem mem_multEmbeddedSemigroup_of_pos {C : AddSubmonoid (Fin p →₀ ℕ)}
    {mo : MonomialOrder (Fin p)} {m : Fin p →₀ ℕ} {k : ℕ} (hm : m ∈ C) (hk : 0 < k)
    {x : Fin p →₀ ℕ} :
    x ∈ multEmbeddedSemigroup C mo m k ↔
      (∃ j < k, x = j • m) ∨ (x ∈ C ∧ mo.toSyn (k • m) ≤ mo.toSyn x) := by
  simp only [mem_multEmbeddedSemigroup, hm, and_true]
  exact ⟨fun h ↦ h.elim (fun hx0 ↦ Or.inl ⟨0, hk, by simp [hx0]⟩) id, Or.inr⟩

/-- Every mult-embedded submonoid `multEmbeddedSemigroup C mo m k` is contained in `C`. -/
theorem multEmbeddedSemigroup_le (C : AddSubmonoid (Fin p →₀ ℕ)) (mo : MonomialOrder (Fin p))
    (m : Fin p →₀ ℕ) (k : ℕ) : multEmbeddedSemigroup C mo m k ≤ C := by
  rintro x (rfl | ⟨j, -, rfl, hm⟩ | ⟨hxC, -⟩)
  · exact C.zero_mem
  · exact nsmul_mem hm j
  · exact hxC

/-- At `k = 0`, `multEmbeddedSemigroup C mo m 0` equals `C`. -/
@[simp]
theorem multEmbeddedSemigroup_zero (C : AddSubmonoid (Fin p →₀ ℕ)) (mo : MonomialOrder (Fin p))
    (m : Fin p →₀ ℕ) : multEmbeddedSemigroup C mo m 0 = C := by
  ext x
  simp only [mem_multEmbeddedSemigroup, Nat.not_lt_zero, false_and, exists_false, false_or,
    zero_smul, map_zero, mo.zero_le, and_true]
  exact ⟨fun hx ↦ hx.elim (fun h0 ↦ h0 ▸ C.zero_mem) id, Or.inr⟩

/-- At `k = 1`, `multEmbeddedSemigroup C mo m 1` coincides with `ordinarySemigroup C mo m`. -/
theorem multEmbeddedSemigroup_one (C : AddSubmonoid (Fin p →₀ ℕ)) (mo : MonomialOrder (Fin p))
    (m : Fin p →₀ ℕ) : multEmbeddedSemigroup C mo m 1 = ordinarySemigroup C mo m := by
  ext x
  simp only [mem_multEmbeddedSemigroup, Nat.lt_one_iff, one_smul, mem_ordinarySemigroup]
  constructor
  · rintro (rfl | ⟨j, rfl, rfl, -⟩ | h)
    · exact Or.inl rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

/-- The ordinary submonoid `ordinarySemigroup C mo (k • m)` is contained in
`multEmbeddedSemigroup C mo m k`. -/
theorem ordinarySemigroup_le_multEmbeddedSemigroup (C : AddSubmonoid (Fin p →₀ ℕ))
    (mo : MonomialOrder (Fin p)) (m : Fin p →₀ ℕ) (k : ℕ) :
    ordinarySemigroup C mo (k • m) ≤ multEmbeddedSemigroup C mo m k := by
  intro x hx
  rw [mem_ordinarySemigroup] at hx
  rcases hx with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)

/-- For `m ∈ C` and `HasFiniteInitialSegments C mo`, `multEmbeddedSemigroup C mo m k` is a
`C`-semigroup. -/
theorem isConeSemigroup_multEmbeddedSemigroup {C : AddSubmonoid (Fin p →₀ ℕ)}
    {mo : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments C mo) {m : Fin p →₀ ℕ}
    (hm : m ∈ C) (k : ℕ) : IsConeSemigroup C (multEmbeddedSemigroup C mo m k) := by
  refine ⟨multEmbeddedSemigroup_le C mo m k, ?_⟩
  have hord := isConeSemigroup_ordinarySemigroup hfin (nsmul_mem hm k)
  exact hord.finite_gaps.subset fun x hx ↦
    ⟨hx.1, fun hxord ↦ hx.2 (ordinarySemigroup_le_multEmbeddedSemigroup C mo m k hxord)⟩

/-- For nonzero `m ∈ C` and `0 < k`, the multiplicity of `multEmbeddedSemigroup C mo m k` with
respect to `mo` is `m`. -/
theorem multiplicity_multEmbeddedSemigroup {C : AddSubmonoid (Fin p →₀ ℕ)}
    {mo : MonomialOrder (Fin p)} {m : Fin p →₀ ℕ} (hm : m ∈ C) (hm0 : m ≠ 0) {k : ℕ}
    (hk : 0 < k) : multiplicity (multEmbeddedSemigroup C mo m k) mo = m := by
  have hm_mem : m ∈ multEmbeddedSemigroup C mo m k := by
    rw [mem_multEmbeddedSemigroup_of_pos hm hk]
    by_cases hk1 : k = 1
    · subst hk1; exact Or.inr ⟨hm, by rw [one_smul]⟩
    · exact Or.inl ⟨1, by omega, (one_smul ℕ m).symm⟩
  have hne : multEmbeddedSemigroup C mo m k ≠ ⊥ := fun hbot ↦
    hm0 (AddSubmonoid.mem_bot.mp (hbot ▸ hm_mem))
  refine (multiplicity_eq_iff hne).mpr ⟨hm_mem, hm0, fun y hy hy0 ↦ ?_⟩
  rw [mem_multEmbeddedSemigroup_of_pos hm hk] at hy
  rcases hy with ⟨j, _, rfl⟩ | ⟨-, hy_le⟩
  · have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hy0 (by simp [h0])
    exact mo.toSyn_monotone fun i ↦ by simpa using Nat.le_mul_of_pos_left (m i) hj0
  · have hmk : mo.toSyn m ≤ mo.toSyn (k • m) := mo.toSyn_monotone fun i ↦ by
      simpa using Nat.le_mul_of_pos_left (m i) hk
    exact hmk.trans hy_le

/-- A submonoid `S ⊆ C` is a *mult-embedded `C`-semigroup* for `mo` if
`S = multEmbeddedSemigroup C mo m k` for some nonzero `m ∈ C` and `0 < k`. -/
def IsMultEmbeddedConeSemigroup (C S : AddSubmonoid (Fin p →₀ ℕ))
    (mo : MonomialOrder (Fin p)) : Prop :=
  ∃ (m : Fin p →₀ ℕ) (k : ℕ), m ∈ C ∧ m ≠ 0 ∧ 0 < k ∧ S = multEmbeddedSemigroup C mo m k

/-- Explicit unfolding of `IsMultEmbeddedConeSemigroup`. -/
theorem isMultEmbeddedConeSemigroup_def (C S : AddSubmonoid (Fin p →₀ ℕ))
    (mo : MonomialOrder (Fin p)) :
    IsMultEmbeddedConeSemigroup C S mo ↔
      ∃ (m : Fin p →₀ ℕ) (k : ℕ), m ∈ C ∧ m ≠ 0 ∧ 0 < k ∧ S = multEmbeddedSemigroup C mo m k := by
  rfl

/-- Every mult-embedded submonoid is a `C`-semigroup when `HasFiniteInitialSegments C mo`. -/
theorem IsMultEmbeddedConeSemigroup.isConeSemigroup {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {mo : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments C mo)
    (hS : IsMultEmbeddedConeSemigroup C S mo) : IsConeSemigroup C S := by
  obtain ⟨m, k, hmC, -, -, rfl⟩ := hS
  exact isConeSemigroup_multEmbeddedSemigroup hfin hmC k

end MultEmbeddedDefinition

/-! ### Degree upper bound on minimal generators and Remark `nota_cota` -/

section UpperBoundAndErratum

private lemma degLex_vec2_nonneg_le {a₁ a₂ b₁ b₂ : ℕ}
    (h : a₁ + a₂ < b₁ + b₂ ∨ (a₁ + a₂ = b₁ + b₂ ∧ a₁ ≤ b₁)) :
    (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 a₁ a₂) ≤
      (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 b₁ b₂) :=
  (degLex_vec2_le_iff a₁ a₂ b₁ b₂).mpr h

/-- Counterexample to the literal upper bound in Section 5 of `arXiv:2409.06376`: for
`m = (0, 2)` and `k = 2`, the minimal generator `(7, 0) ∈ msg(S)` has degree `7`, strictly
exceeding `deg(mult_0(S)) + deg(mult_1(S)) = 4 + 2 = 6` (because `mult_1(S) = (0, 2)` rather
than `mult_1(S_{2m}) = (0, 4)`). -/
theorem erratum_multEmbedded_upperbound_axis :
    let m := vec2 0 2
    let S := multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) m 2
    rayMultiplicity ⊤ S (coordRay2 0) = vec2 4 0 ∧
      rayMultiplicity ⊤ S (coordRay2 1) = vec2 0 2 ∧
      vec2 7 0 ∈ msg S ∧
      (rayMultiplicity ⊤ S (coordRay2 0)).degree +
          (rayMultiplicity ⊤ S (coordRay2 1)).degree <
        (vec2 7 0).degree := by
  intro m S
  have hS : IsConeSemigroup ⊤ S :=
    isConeSemigroup_multEmbeddedSemigroup (hasFiniteInitialSegments_degLex ⊤) trivial 2
  have hτ₀ : IsExtremalRay ⊤ (coordRay2 0) := isExtremalRay_coordRay2 0
  have hτ₁ : IsExtremalRay ⊤ (coordRay2 1) := isExtremalRay_coordRay2 1
  have hr₀ : rayMultiplicity ⊤ S (coordRay2 0) = vec2 4 0 := by
    refine (rayMultiplicity_eq_iff hτ₀ hS).mpr ⟨?_, ?_, by simp, fun y hyτ hyS hy0 ↦ ?_⟩
    · rw [mem_ray_iff_exists_nsmul hτ₀]; exact ⟨4, by simp⟩
    · refine Or.inr (Or.inr ⟨trivial, ?_⟩)
      rw [show (2 : ℕ) • m = vec2 0 4 by simp [m]]
      exact degLex_vec2_nonneg_le (by omega)
    · obtain ⟨j, rfl⟩ := (mem_ray_iff_exists_nsmul hτ₀).mp hyτ
      rw [rayGen_coordRay2_zero hτ₀, nsmul_vec2, mul_one, mul_zero] at hyS hy0 ⊢
      rcases hyS with h0 | ⟨q, -, hq, -⟩ | ⟨-, hle⟩
      · exact (hy0 h0).elim
      · have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hq
        simp only [m, nsmul_vec2, vec2_apply_one] at h1
        have hq0 : q = 0 := by omega
        exact (hy0 (by simpa [hq0] using hq)).elim
      · rw [show (2 : ℕ) • m = vec2 0 4 by simp [m], degLex_vec2_le_iff] at hle
        simp [show 4 ≤ j by omega]
  have hr₁ : rayMultiplicity ⊤ S (coordRay2 1) = vec2 0 2 := by
    refine (rayMultiplicity_eq_iff hτ₁ hS).mpr ⟨?_, ?_, by simp, fun y hyτ hyS hy0 ↦ ?_⟩
    · rw [mem_ray_iff_exists_nsmul hτ₁]; exact ⟨2, by simp⟩
    · exact Or.inr (Or.inl ⟨1, by decide, by simp [m], trivial⟩)
    · obtain ⟨j, rfl⟩ := (mem_ray_iff_exists_nsmul hτ₁).mp hyτ
      rw [rayGen_coordRay2_one hτ₁, nsmul_vec2, mul_zero, mul_one] at hyS hy0 ⊢
      rcases hyS with h0 | ⟨q, hq2, hq, -⟩ | ⟨-, hle⟩
      · exact (hy0 h0).elim
      · have hq1 : q = 1 := by
          by_contra hne
          have hq0 : q = 0 := by omega
          exact hy0 (by simpa [hq0] using hq)
        have hj2 : j = 2 := by
          have := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hq
          simpa [m, hq1] using this
        simp [hj2]
      · rw [show (2 : ℕ) • m = vec2 0 4 by simp [m], degLex_vec2_le_iff] at hle
        simp [show 2 ≤ j by omega]
  have h70 : vec2 7 0 ∈ msg S := by
    refine ⟨Or.inr (Or.inr ⟨trivial, ?_⟩), by simp, fun y hy z hz hsum ↦ ?_⟩
    · rw [show (2 : ℕ) • m = vec2 0 4 by simp [m]]
      exact degLex_vec2_nonneg_le (by omega)
    · have hy1_0 : y 1 = 0 ∧ z 1 = 0 := by
        have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hsum
        simp only [vec2_apply_one, Finsupp.coe_add, Pi.add_apply] at h1
        omega
      have h0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hsum
      simp only [vec2_apply_zero, Finsupp.coe_add, Pi.add_apply] at h0
      have hy_ge : y = 0 ∨ 4 ≤ y 0 := by
        rcases hy with rfl | ⟨q, -, hq, -⟩ | ⟨-, hle⟩
        · exact Or.inl rfl
        · have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hq
          simp only [hy1_0.1, m, nsmul_vec2, vec2_apply_one] at h1
          have hq0 : q = 0 := by omega
          exact Or.inl (by simpa [hq0] using hq)
        · rw [eq_vec2 y, show (2 : ℕ) • m = vec2 0 4 by simp [m], degLex_vec2_le_iff] at hle
          exact Or.inr (by omega)
      have hz_ge : z = 0 ∨ 4 ≤ z 0 := by
        rcases hz with rfl | ⟨q, -, hq, -⟩ | ⟨-, hle⟩
        · exact Or.inl rfl
        · have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hq
          simp only [hy1_0.2, m, nsmul_vec2, vec2_apply_one] at h1
          have hq0 : q = 0 := by omega
          exact Or.inl (by simpa [hq0] using hq)
        · rw [eq_vec2 z, show (2 : ℕ) • m = vec2 0 4 by simp [m], degLex_vec2_le_iff] at hle
          exact Or.inr (by omega)
      rcases hy_ge with rfl | hy4
      · exact Or.inl rfl
      · rcases hz_ge with rfl | hz4
        · exact Or.inr rfl
        · omega
  refine ⟨hr₀, hr₁, h70, ?_⟩
  rw [hr₀, hr₁, degree_vec2, degree_vec2, degree_vec2]
  omega

/-- Remark `nota_cota`: for the ordinary semigroup `S_{k • m}` in `ℕ²` under `degLex`, the sum
of the degrees of the two coordinate ray multiplicities is `2 * k * (m₁ + m₂)` when `m₁ = 0` and
`2 * k * (m₁ + m₂) + 1` when `m₁ ≠ 0`. -/
theorem remark_nota_cota {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0) :
    let S_km := ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (k • vec2 m₁ m₂)
    (rayMultiplicity ⊤ S_km (coordRay2 0)).degree +
        (rayMultiplicity ⊤ S_km (coordRay2 1)).degree =
      if m₁ = 0 then 2 * k * (m₁ + m₂) else 2 * k * (m₁ + m₂) + 1 := by
  intro S_km
  have hm_sum : 0 < m₁ + m₂ := by
    have := mt vec2_eq_zero_iff.mpr hm0
    omega
  have hkm0 : vec2 (k * m₁) (k * m₂) ≠ 0 := by
    simp only [ne_eq, vec2_eq_zero_iff]
    intro ⟨h1, h2⟩
    have : k * (m₁ + m₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with rfl | h0 <;> omega
  have hS_km : S_km = ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2))
      (vec2 (k * m₁) (k * m₂)) := by
    simp [S_km, nsmul_vec2]
  rw [hS_km, rayMultiplicity_ordinary_top_degLex_zero hkm0,
    rayMultiplicity_ordinary_top_degLex_one hkm0]
  by_cases hm1 : m₁ = 0
  · simp [hm1]; ring
  · have hkm1 : k * m₁ ≠ 0 := mul_ne_zero hk.ne' hm1
    simp [hm1, hkm1]; ring

private lemma mem_ordinary_top_degLex_of_lt_deg {k m₁ m₂ : ℕ} {s : Fin 2 →₀ ℕ}
    (hdeg : k * (m₁ + m₂) < s.degree) :
    s ∈ ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (k • vec2 m₁ m₂) := by
  rw [mem_ordinarySemigroup]
  refine Or.inr ⟨trivial, ?_⟩
  rw [eq_vec2 s, nsmul_vec2, degLex_vec2_le_iff]
  have hs_deg : s 0 + s 1 = s.degree := by rw [← degree_vec2, ← eq_vec2 s]
  refine Or.inl ?_
  calc
    k * m₁ + k * m₂ = k * (m₁ + m₂) := by ring
    _ < s 0 + s 1 := by omega

/-- Repaired upper bound on minimal generators of a mult-embedded `ℕ²`-semigroup under `degLex`:
every element `x ∈ ℕ²` with degree strictly exceeding
`deg(mult_0(S_{k • m})) + deg(mult_1(S_{k • m}))` is not a minimal generator of `S`. -/
theorem lemma_multEmbedded_upperboundMSG {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0)
    {x : Fin 2 →₀ ℕ} :
    let S := multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 m₁ m₂) k
    let S_km := ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (k • vec2 m₁ m₂)
    (rayMultiplicity ⊤ S_km (coordRay2 0)).degree +
          (rayMultiplicity ⊤ S_km (coordRay2 1)).degree <
        x.degree →
      x ∉ msg S := by
  intro S S_km hdeg hx_msg
  rw [remark_nota_cota hk hm0] at hdeg
  have hm_sum : 0 < m₁ + m₂ := by
    have := mt vec2_eq_zero_iff.mpr hm0
    omega
  set d := k * (m₁ + m₂)
  have hd_pos : 0 < d := Nat.mul_pos hk hm_sum
  have h2kd : 2 * k * (m₁ + m₂) = 2 * d := by dsimp [d]; ring
  rw [h2kd] at hdeg
  have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
  have hS_sub : S_km ≤ S := ordinarySemigroup_le_multEmbeddedSemigroup _ _ _ _
  by_cases hx0 : d ≤ x 0
  · let s := vec2 d 0
    let t := vec2 (x 0 - d) (x 1)
    have hs_mem : s ∈ S := by
      refine hS_sub ?_
      rw [mem_ordinarySemigroup]
      refine Or.inr ⟨trivial, ?_⟩
      rw [nsmul_vec2, degLex_vec2_le_iff]
      exact Or.inr ⟨by dsimp [d]; ring, by dsimp [d]; nlinarith⟩
    have ht_deg : d < t.degree := by
      simp only [t, degree_vec2]
      split_ifs at hdeg <;> omega
    have ht_mem : t ∈ S := hS_sub (mem_ordinary_top_degLex_of_lt_deg ht_deg)
    have hsum : x = s + t := by
      rw [eq_vec2 x]; simp only [s, t, vec2_add, vec2_inj]; omega
    rcases hx_msg.2.2 s hs_mem t ht_mem hsum with hs0 | ht0
    · have : s.degree = 0 := by rw [hs0, map_zero]
      simp only [s, degree_vec2, add_zero] at this
      omega
    · have : t.degree = 0 := by rw [ht0, map_zero]
      omega
  · let extra := if m₁ = 0 then 0 else 1
    have hextra_lt : d + extra ≤ x 1 := by
      simp only [extra]
      split_ifs at hdeg ⊢ <;> omega
    let s := vec2 0 (d + extra)
    let t := vec2 (x 0) (x 1 - (d + extra))
    have hs_mem : s ∈ S := by
      refine hS_sub ?_
      rw [mem_ordinarySemigroup]
      refine Or.inr ⟨trivial, ?_⟩
      rw [nsmul_vec2, degLex_vec2_le_iff]
      simp only [extra]
      split_ifs with hm1
      · exact Or.inr ⟨by dsimp [d]; rw [hm1]; ring, by rw [hm1, mul_zero]⟩
      · exact Or.inl (by dsimp [d]; linarith)
    have ht_deg : d < t.degree := by
      simp only [t, degree_vec2, extra]
      split_ifs at hdeg ⊢ <;> omega
    have ht_mem : t ∈ S := hS_sub (mem_ordinary_top_degLex_of_lt_deg ht_deg)
    have hsum : x = s + t := by
      rw [eq_vec2 x]; simp only [s, t, vec2_add, vec2_inj]; omega
    rcases hx_msg.2.2 s hs_mem t ht_mem hsum with hs0 | ht0
    · have : s.degree = 0 := by rw [hs0, map_zero]
      simp only [s, degree_vec2, zero_add] at this
      omega
    · have : t.degree = 0 := by rw [ht0, map_zero]
      omega

end UpperBoundAndErratum

/-! ### Theorem `thrmEmbedded`: minimal generators and embedding dimension -/

section TheoremEmbedded

/-- First piece `{vec2 m₁ m₂}` of the minimal generating set in Theorem `thrmEmbedded`. -/
noncomputable def multEmbeddedPiece1 (m₁ m₂ : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {vec2 m₁ m₂}

/-- Explicit unfolding of `multEmbeddedPiece1`. -/
theorem multEmbeddedPiece1_def (m₁ m₂ : ℕ) :
    multEmbeddedPiece1 m₁ m₂ = {vec2 m₁ m₂} := by rfl

/-- Membership characterization for `multEmbeddedPiece1`. -/
@[simp]
theorem mem_multEmbeddedPiece1 {m₁ m₂ : ℕ} {x : Fin 2 →₀ ℕ} :
    x ∈ multEmbeddedPiece1 m₁ m₂ ↔ x = vec2 m₁ m₂ := by rfl

/-- Second piece `(k • m, (k + 1) • m)_{degLex}` of the minimal generating set in Theorem
`thrmEmbedded`. -/
noncomputable def multEmbeddedPiece2 (m₁ m₂ k : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {x : Fin 2 →₀ ℕ |
    (MonomialOrder.degLex (σ := Fin 2)).toSyn (k • vec2 m₁ m₂) <
        (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
      (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
        (MonomialOrder.degLex (σ := Fin 2)).toSyn ((k + 1) • vec2 m₁ m₂)}

/-- Explicit unfolding of `multEmbeddedPiece2`. -/
theorem multEmbeddedPiece2_def (m₁ m₂ k : ℕ) :
    multEmbeddedPiece2 m₁ m₂ k =
      {x : Fin 2 →₀ ℕ |
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (k • vec2 m₁ m₂) <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn ((k + 1) • vec2 m₁ m₂)} := by
  rfl

/-- Membership characterization for `multEmbeddedPiece2`. -/
@[simp]
theorem mem_multEmbeddedPiece2 {m₁ m₂ k : ℕ} {x : Fin 2 →₀ ℕ} :
    x ∈ multEmbeddedPiece2 m₁ m₂ k ↔
      (MonomialOrder.degLex (σ := Fin 2)).toSyn (k • vec2 m₁ m₂) <
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
        (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
          (MonomialOrder.degLex (σ := Fin 2)).toSyn ((k + 1) • vec2 m₁ m₂) := by
  rfl

/-- Third piece `{x | (k + 1) * (m₁ + m₂) ≤ x.degree ≤ 2 * k * (m₁ + m₂) - 1 ∧ x 1 < m₂}` of
the minimal generating set in Theorem `thrmEmbedded`. -/
def multEmbeddedPiece3 (m₁ m₂ k : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {x : Fin 2 →₀ ℕ |
    (k + 1) * (m₁ + m₂) ≤ x.degree ∧ x.degree ≤ 2 * k * (m₁ + m₂) - 1 ∧ x 1 < m₂}

/-- Explicit unfolding of `multEmbeddedPiece3`. -/
theorem multEmbeddedPiece3_def (m₁ m₂ k : ℕ) :
    multEmbeddedPiece3 m₁ m₂ k =
      {x : Fin 2 →₀ ℕ |
        (k + 1) * (m₁ + m₂) ≤ x.degree ∧ x.degree ≤ 2 * k * (m₁ + m₂) - 1 ∧ x 1 < m₂} := by
  rfl

/-- Membership characterization for `multEmbeddedPiece3`. -/
@[simp]
theorem mem_multEmbeddedPiece3 {m₁ m₂ k : ℕ} {x : Fin 2 →₀ ℕ} :
    x ∈ multEmbeddedPiece3 m₁ m₂ k ↔
      (k + 1) * (m₁ + m₂) ≤ x.degree ∧ x.degree ≤ 2 * k * (m₁ + m₂) - 1 ∧ x 1 < m₂ := by
  rfl

/-- Fourth piece `{x | (k + 1) * (m₁ + m₂) + 1 ≤ x.degree ≤ 2 * k * (m₁ + m₂) + 1 ∧ x 0 < m₁}`
of the minimal generating set in Theorem `thrmEmbedded`. -/
def multEmbeddedPiece4 (m₁ m₂ k : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {x : Fin 2 →₀ ℕ |
    (k + 1) * (m₁ + m₂) + 1 ≤ x.degree ∧ x.degree ≤ 2 * k * (m₁ + m₂) + 1 ∧ x 0 < m₁}

/-- Explicit unfolding of `multEmbeddedPiece4`. -/
theorem multEmbeddedPiece4_def (m₁ m₂ k : ℕ) :
    multEmbeddedPiece4 m₁ m₂ k =
      {x : Fin 2 →₀ ℕ |
        (k + 1) * (m₁ + m₂) + 1 ≤ x.degree ∧ x.degree ≤ 2 * k * (m₁ + m₂) + 1 ∧ x 0 < m₁} := by
  rfl

/-- Membership characterization for `multEmbeddedPiece4`. -/
@[simp]
theorem mem_multEmbeddedPiece4 {m₁ m₂ k : ℕ} {x : Fin 2 →₀ ℕ} :
    x ∈ multEmbeddedPiece4 m₁ m₂ k ↔
      (k + 1) * (m₁ + m₂) + 1 ≤ x.degree ∧ x.degree ≤ 2 * k * (m₁ + m₂) + 1 ∧ x 0 < m₁ := by
  rfl

/-- Pairwise disjointness of the four pieces `multEmbeddedPiece1..4` in Theorem `thrmEmbedded`
for `0 < k` and `vec2 m₁ m₂ ≠ 0`. -/
theorem thm_thrmEmbedded_pairwise_disjoint {m₁ m₂ k : ℕ} (hk : 0 < k)
    (hm0 : vec2 m₁ m₂ ≠ 0) :
    Disjoint (multEmbeddedPiece1 m₁ m₂) (multEmbeddedPiece2 m₁ m₂ k) ∧
      Disjoint (multEmbeddedPiece1 m₁ m₂) (multEmbeddedPiece3 m₁ m₂ k) ∧
      Disjoint (multEmbeddedPiece1 m₁ m₂) (multEmbeddedPiece4 m₁ m₂ k) ∧
      Disjoint (multEmbeddedPiece2 m₁ m₂ k) (multEmbeddedPiece3 m₁ m₂ k) ∧
      Disjoint (multEmbeddedPiece2 m₁ m₂ k) (multEmbeddedPiece4 m₁ m₂ k) ∧
      Disjoint (multEmbeddedPiece3 m₁ m₂ k) (multEmbeddedPiece4 m₁ m₂ k) := by
  have hm_sum : 0 < m₁ + m₂ := by
    have := mt vec2_eq_zero_iff.mpr hm0
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [mem_multEmbeddedPiece1] at hx₁
    subst hx₁
    rw [mem_multEmbeddedPiece2] at hx₂
    have hlt := hx₂.1
    rw [nsmul_vec2, degLex_vec2_lt_iff] at hlt
    rcases hlt with hdeg | ⟨hdeg, hfst⟩
    · nlinarith
    · have hk1 : k = 1 := by nlinarith
      rw [hk1, one_mul] at hfst
      exact lt_irrefl _ hfst
  · refine Set.disjoint_left.mpr fun x hx₁ hx₃ ↦ ?_
    rw [mem_multEmbeddedPiece1] at hx₁
    subst hx₁
    rw [mem_multEmbeddedPiece3, degree_vec2] at hx₃
    nlinarith
  · refine Set.disjoint_left.mpr fun x hx₁ hx₄ ↦ ?_
    rw [mem_multEmbeddedPiece1] at hx₁
    subst hx₁
    rw [mem_multEmbeddedPiece4, degree_vec2] at hx₄
    nlinarith
  · refine Set.disjoint_left.mpr fun x hx₂ hx₃ ↦ ?_
    rw [mem_multEmbeddedPiece2] at hx₂
    rw [mem_multEmbeddedPiece3] at hx₃
    have hlt := hx₂.2
    rw [eq_vec2 x, nsmul_vec2, degLex_vec2_lt_iff] at hlt
    have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
    have hmul : (k + 1) * m₁ + (k + 1) * m₂ = (k + 1) * (m₁ + m₂) := by ring
    rcases hlt with hdeg | ⟨heq, hfst⟩
    · omega
    · nlinarith
  · refine Set.disjoint_left.mpr fun x hx₂ hx₄ ↦ ?_
    rw [mem_multEmbeddedPiece2] at hx₂
    rw [mem_multEmbeddedPiece4] at hx₄
    have hlt := hx₂.2
    rw [eq_vec2 x, nsmul_vec2, degLex_vec2_lt_iff] at hlt
    have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
    have hmul : (k + 1) * m₁ + (k + 1) * m₂ = (k + 1) * (m₁ + m₂) := by ring
    rcases hlt with hdeg | ⟨heq, -⟩ <;> omega
  · refine Set.disjoint_left.mpr fun x hx₃ hx₄ ↦ ?_
    rw [mem_multEmbeddedPiece3] at hx₃
    rw [mem_multEmbeddedPiece4] at hx₄
    have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
    nlinarith

private lemma vec2_sum_pos {m₁ m₂ : ℕ} (hm0 : vec2 m₁ m₂ ≠ 0) : 0 < m₁ + m₂ := by
  have := mt vec2_eq_zero_iff.mpr hm0
  omega

private lemma piece_subset_msg {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0) :
    multEmbeddedPiece1 m₁ m₂ ∪ multEmbeddedPiece2 m₁ m₂ k ∪
        multEmbeddedPiece3 m₁ m₂ k ∪ multEmbeddedPiece4 m₁ m₂ k ⊆
      msg (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 m₁ m₂) k) := by
  let mo := MonomialOrder.degLex (σ := Fin 2)
  let m := vec2 m₁ m₂
  let S := multEmbeddedSemigroup ⊤ mo m k
  have hm_sum : 0 < m₁ + m₂ := vec2_sum_pos hm0
  intro x hx
  rcases hx with ((hx₁ | hx₂) | hx₃) | hx₄
  · rw [mem_multEmbeddedPiece1] at hx₁
    subst hx₁
    have hm_mult : multiplicity S mo = m :=
      multiplicity_multEmbeddedSemigroup (C := ⊤) (mo := mo) trivial hm0 hk
    have hne : S ≠ ⊥ := fun hbot ↦ hm0 (AddSubmonoid.mem_bot.mp (hbot ▸ by
      dsimp [S]
      rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk]
      by_cases hk1 : k = 1
      · subst hk1; exact Or.inr ⟨trivial, by rw [one_smul]⟩
      · exact Or.inl ⟨1, by omega, (one_smul ℕ m).symm⟩))
    change m ∈ msg S
    rw [← hm_mult]
    exact multiplicity_mem_msg hne
  · rw [mem_multEmbeddedPiece2] at hx₂
    have hxS : x ∈ S := Or.inr (Or.inr ⟨trivial, hx₂.1.le⟩)
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hx₂
      exact (not_lt_of_ge (mo.zero_le _)) hx₂.1
    refine ⟨hxS, hx0, fun s hs t ht hst ↦ ?_⟩
    by_contra! hne
    rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hs ht
    rcases hs with ⟨j₁, -, rfl⟩ | ⟨-, hs_le⟩
    · have hj₁ : 0 < j₁ := Nat.pos_of_ne_zero fun h0 ↦ hne.1 (by simp [h0])
      rcases ht with ⟨j₂, -, rfl⟩ | ⟨-, ht_le⟩
      · have hj₂ : 0 < j₂ := Nat.pos_of_ne_zero fun h0 ↦ hne.2 (by simp [h0])
        have hsum_m : x = (j₁ + j₂) • m := by rw [hst, add_nsmul]
        rw [hsum_m] at hx₂
        have hk_lt : k < j₁ + j₂ := by
          by_contra hle
          have hle_syn : mo.toSyn ((j₁ + j₂) • m) ≤ mo.toSyn (k • m) :=
            mo.toSyn_monotone fun i ↦ by
              simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
              exact Nat.mul_le_mul_right (m i) (Nat.le_of_not_lt hle)
          exact (not_lt_of_ge hle_syn) hx₂.1
        have hlt_k1 : j₁ + j₂ < k + 1 := by
          by_contra hle
          have hge_syn : mo.toSyn ((k + 1) • m) ≤ mo.toSyn ((j₁ + j₂) • m) :=
            mo.toSyn_monotone fun i ↦ by
              simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
              exact Nat.mul_le_mul_right (m i) (Nat.le_of_not_lt hle)
          exact (not_lt_of_ge hge_syn) hx₂.2
        omega
      · have hle_m : mo.toSyn m ≤ mo.toSyn (j₁ • m) := mo.toSyn_monotone fun i ↦ by
          simpa using Nat.le_mul_of_pos_left (m i) hj₁
        have hge : mo.toSyn ((k + 1) • m) ≤ mo.toSyn x := by
          rw [hst, add_nsmul, one_nsmul, map_add, map_add, add_comm (mo.toSyn (k • m))]
          exact add_le_add hle_m ht_le
        exact (not_lt_of_ge hge) hx₂.2
    · rcases ht with ⟨j₂, -, rfl⟩ | ⟨-, ht_le⟩
      · have hj₂ : 0 < j₂ := Nat.pos_of_ne_zero fun h0 ↦ hne.2 (by simp [h0])
        have hle_m : mo.toSyn m ≤ mo.toSyn (j₂ • m) := mo.toSyn_monotone fun i ↦ by
          simpa using Nat.le_mul_of_pos_left (m i) hj₂
        have hge : mo.toSyn ((k + 1) • m) ≤ mo.toSyn x := by
          rw [hst, add_nsmul, one_nsmul, map_add, map_add]
          exact add_le_add hs_le hle_m
        exact (not_lt_of_ge hge) hx₂.2
      · have hge : mo.toSyn ((k + 1) • m) ≤ mo.toSyn x := by
          have hk1 : mo.toSyn ((k + 1) • m) ≤ mo.toSyn (2 • (k • m)) :=
            mo.toSyn_monotone fun i ↦ by
              simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
              nlinarith
          refine hk1.trans ?_
          rw [hst, two_nsmul, map_add, map_add]
          exact add_le_add hs_le ht_le
        exact (not_lt_of_ge hge) hx₂.2
  · rw [mem_multEmbeddedPiece3] at hx₃
    have hx_lt : mo.toSyn (k • m) < mo.toSyn x := by
      rw [eq_vec2 x, nsmul_vec2, degLex_vec2_lt_iff]
      have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
      exact Or.inl (by nlinarith)
    have hxS : x ∈ S := Or.inr (Or.inr ⟨trivial, hx_lt.le⟩)
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hx_lt; exact (not_lt_of_ge (mo.zero_le _)) hx_lt
    refine ⟨hxS, hx0, fun s hs t ht hst ↦ ?_⟩
    by_contra! hne
    have hs1 : s 1 < m₂ := by
      have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hst
      simp only [Finsupp.coe_add, Pi.add_apply] at h1
      omega
    have ht1 : t 1 < m₂ := by
      have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hst
      simp only [Finsupp.coe_add, Pi.add_apply] at h1
      omega
    rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hs ht
    have hs_deg : k * (m₁ + m₂) ≤ s.degree := by
      rcases hs with ⟨j, -, rfl⟩ | ⟨-, hs_le⟩
      · have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hne.1 (by simp [h0])
        simp only [nsmul_vec2, vec2_apply_one] at hs1
        nlinarith
      · have hle := (isPrimaryWeight_degLex 2).primaryWeight_le_of_le hs_le
        rw [primaryWeight_nsmul, primaryWeight_eq_degree_of_ones, primaryWeight_eq_degree_of_ones,
          degree_vec2] at hle
        exact_mod_cast hle
    have ht_deg : k * (m₁ + m₂) ≤ t.degree := by
      rcases ht with ⟨j, -, rfl⟩ | ⟨-, ht_le⟩
      · have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hne.2 (by simp [h0])
        simp only [nsmul_vec2, vec2_apply_one] at ht1
        nlinarith
      · have hle := (isPrimaryWeight_degLex 2).primaryWeight_le_of_le ht_le
        rw [primaryWeight_nsmul, primaryWeight_eq_degree_of_ones, primaryWeight_eq_degree_of_ones,
          degree_vec2] at hle
        exact_mod_cast hle
    have hdeg_sum : x.degree = s.degree + t.degree := by rw [hst, map_add]
    have hpos : 1 ≤ 2 * k * (m₁ + m₂) := by nlinarith
    have hx_lt_deg : x.degree + 1 ≤ 2 * k * (m₁ + m₂) := Nat.add_le_of_le_sub hpos hx₃.2.1
    nlinarith
  · rw [mem_multEmbeddedPiece4] at hx₄
    have hx_lt : mo.toSyn (k • m) < mo.toSyn x := by
      rw [eq_vec2 x, nsmul_vec2, degLex_vec2_lt_iff]
      have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
      exact Or.inl (by nlinarith)
    have hxS : x ∈ S := Or.inr (Or.inr ⟨trivial, hx_lt.le⟩)
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hx_lt; exact (not_lt_of_ge (mo.zero_le _)) hx_lt
    refine ⟨hxS, hx0, fun s hs t ht hst ↦ ?_⟩
    by_contra! hne
    have hs0 : s 0 < m₁ := by
      have h0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hst
      simp only [Finsupp.coe_add, Pi.add_apply] at h0
      omega
    have ht0 : t 0 < m₁ := by
      have h0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hst
      simp only [Finsupp.coe_add, Pi.add_apply] at h0
      omega
    rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hs ht
    have hs_deg : k * (m₁ + m₂) + 1 ≤ s.degree := by
      rcases hs with ⟨j, -, rfl⟩ | ⟨-, hs_le⟩
      · have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hne.1 (by simp [h0])
        simp only [nsmul_vec2, vec2_apply_zero] at hs0
        nlinarith
      · rw [eq_vec2 s, nsmul_vec2, degLex_vec2_le_iff] at hs_le
        have hs_sum : s 0 + s 1 = s.degree := by rw [← degree_vec2, ← eq_vec2 s]
        rcases hs_le with hlt | ⟨heq, hfst⟩ <;> nlinarith
    have ht_deg : k * (m₁ + m₂) + 1 ≤ t.degree := by
      rcases ht with ⟨j, -, rfl⟩ | ⟨-, ht_le⟩
      · have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hne.2 (by simp [h0])
        simp only [nsmul_vec2, vec2_apply_zero] at ht0
        nlinarith
      · rw [eq_vec2 t, nsmul_vec2, degLex_vec2_le_iff] at ht_le
        have ht_sum : t 0 + t 1 = t.degree := by rw [← degree_vec2, ← eq_vec2 t]
        rcases ht_le with hlt | ⟨heq, hfst⟩ <;> nlinarith
    have hdeg_sum : x.degree = s.degree + t.degree := by rw [hst, map_add]
    nlinarith

private lemma msg_subset_piece {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0) :
    msg (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 m₁ m₂) k) ⊆
      multEmbeddedPiece1 m₁ m₂ ∪ multEmbeddedPiece2 m₁ m₂ k ∪
        multEmbeddedPiece3 m₁ m₂ k ∪ multEmbeddedPiece4 m₁ m₂ k := by
  let mo := MonomialOrder.degLex (σ := Fin 2)
  let m := vec2 m₁ m₂
  let S := multEmbeddedSemigroup ⊤ mo m k
  have hm_sum : 0 < m₁ + m₂ := vec2_sum_pos hm0
  have hm_mem : m ∈ S := by
    dsimp [S]
    rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk]
    by_cases hk1 : k = 1
    · subst hk1; exact Or.inr ⟨trivial, by rw [one_smul]⟩
    · exact Or.inl ⟨1, by omega, (one_smul ℕ m).symm⟩
  intro x hx_msg
  by_contra hx_not
  have hxS : x ∈ S := hx_msg.1
  have hx0 : x ≠ 0 := hx_msg.2.1
  have hx1 : x ∉ multEmbeddedPiece1 m₁ m₂ := fun h ↦ hx_not (Or.inl (Or.inl (Or.inl h)))
  have hx2 : x ∉ multEmbeddedPiece2 m₁ m₂ k := fun h ↦ hx_not (Or.inl (Or.inl (Or.inr h)))
  have hx3 : x ∉ multEmbeddedPiece3 m₁ m₂ k := fun h ↦ hx_not (Or.inl (Or.inr h))
  have hx4 : x ∉ multEmbeddedPiece4 m₁ m₂ k := fun h ↦ hx_not (Or.inr h)
  have hnot_decomp : ∀ s ∈ S, ∀ t ∈ S, x = s + t → s = 0 ∨ t = 0 := hx_msg.2.2
  have hkm_mem : k • m ∈ S := Or.inr (Or.inr ⟨trivial, le_rfl⟩)
  have hkm0 : k • m ≠ 0 := fun h0 ↦ by
    have hdeg : (k • m).degree = 0 := by rw [h0, map_zero]
    rw [nsmul_vec2, degree_vec2] at hdeg
    nlinarith
  rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hxS
  rcases hxS with ⟨j, hjk, rfl⟩ | ⟨-, hx_ge⟩
  · have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hx0 (by simp [h0])
    have hj1 : j ≠ 1 := fun h1 ↦ hx1 (by simp [h1, m])
    have hj2 : 2 ≤ j := by omega
    have hj1_pos : 0 < j - 1 := by omega
    have hjm_mem : (j - 1) • m ∈ S :=
      (mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk).mpr (Or.inl ⟨j - 1, by omega, rfl⟩)
    have hjm0 : (j - 1) • m ≠ 0 := fun h0 ↦ by
      have hdeg : ((j - 1) • m).degree = 0 := by rw [h0, map_zero]
      rw [nsmul_vec2, degree_vec2] at hdeg
      nlinarith
    have hsum : j • m = m + (j - 1) • m := by
      conv_lhs => rw [show j = 1 + (j - 1) by omega, add_nsmul, one_nsmul]
    rcases hnot_decomp m hm_mem ((j - 1) • m) hjm_mem hsum with h | h
    · exact hm0 h
    · exact hjm0 h
  · by_cases hxeq_k : x = k • m
    · subst hxeq_k
      have hk1 : k ≠ 1 := fun h1 ↦ hx1 (by simp [h1, m])
      have hk2 : 2 ≤ k := by omega
      have hk1_pos : 0 < k - 1 := by omega
      have hkm1_mem : (k - 1) • m ∈ S :=
        (mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk).mpr (Or.inl ⟨k - 1, by omega, rfl⟩)
      have hkm1_0 : (k - 1) • m ≠ 0 := fun h0 ↦ by
        have hdeg : ((k - 1) • m).degree = 0 := by rw [h0, map_zero]
        rw [nsmul_vec2, degree_vec2] at hdeg
        nlinarith
      have hsum : k • m = m + (k - 1) • m := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, add_nsmul, one_nsmul]
      rcases hnot_decomp m hm_mem ((k - 1) • m) hkm1_mem hsum with h | h
      · exact hm0 h
      · exact hkm1_0 h
    · have hkm_lt : mo.toSyn (k • m) < mo.toSyn x :=
        lt_of_le_of_ne hx_ge (mt (fun h ↦ mo.toSyn.injective h) (Ne.symm hxeq_k))
      have hk1_le : mo.toSyn ((k + 1) • m) ≤ mo.toSyn x := by
        by_contra! hlt
        exact hx2 ⟨hkm_lt, hlt⟩
      by_cases hxeq_k1 : x = (k + 1) • m
      · have hsum : x = m + k • m := by
          rw [hxeq_k1, add_nsmul, one_nsmul, add_comm]
        rcases hnot_decomp m hm_mem (k • m) hkm_mem hsum with h | h
        · exact hm0 h
        · exact hkm0 h
      · have hk1_lt : mo.toSyn ((k + 1) • m) < mo.toSyn x :=
          lt_of_le_of_ne hk1_le (mt (fun h ↦ mo.toSyn.injective h) (Ne.symm hxeq_k1))
        by_cases hle_m : m₁ ≤ x 0 ∧ m₂ ≤ x 1
        · let y := vec2 (x 0 - m₁) (x 1 - m₂)
          have hsum : x = m + y := by
            rw [eq_vec2 x]; simp only [m, y, vec2_add, vec2_inj]; omega
          have hkm_lt_y : mo.toSyn (k • m) < mo.toSyn y := by
            have hk1_eq : m + k • m = (k + 1) • m := by rw [add_comm, add_nsmul, one_nsmul]
            have hadd : mo.toSyn (m + k • m) < mo.toSyn (m + y) := by
              rw [← hsum, hk1_eq]
              exact hk1_lt
            rwa [map_add, map_add, add_lt_add_iff_left] at hadd
          have hyS : y ∈ S := Or.inr (Or.inr ⟨trivial, hkm_lt_y.le⟩)
          have hy0 : y ≠ 0 := fun h0 ↦ by
            rw [h0, map_zero] at hkm_lt_y
            exact (not_lt_of_ge (mo.zero_le _)) hkm_lt_y
          rcases hnot_decomp m hm_mem y hyS hsum with h | h
          · exact hm0 h
          · exact hy0 h
        · have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
          have hdeg_k1 : (k + 1) * (m₁ + m₂) ≤ x.degree := by
            have hle := (isPrimaryWeight_degLex 2).primaryWeight_le_of_le hk1_lt.le
            rw [primaryWeight_nsmul, primaryWeight_eq_degree_of_ones,
              primaryWeight_eq_degree_of_ones, degree_vec2] at hle
            exact_mod_cast hle
          by_cases hx1_lt : x 1 < m₂
          · have hx_deg_ge : 2 * k * (m₁ + m₂) ≤ x.degree := by
              by_contra! hlt
              exact hx3 ⟨hdeg_k1, by omega, hx1_lt⟩
            let d := m₁ + m₂
            let s := vec2 (k * d) 0
            let t := vec2 (x 0 - k * d) (x 1)
            have hs_mem : s ∈ S := Or.inr (Or.inr ⟨trivial, by
              rw [nsmul_vec2, degLex_vec2_le_iff]
              exact Or.inr ⟨by dsimp [d]; ring, by dsimp [d]; nlinarith⟩⟩)
            have hs0 : s ≠ 0 := by
              simp only [s, ne_eq, vec2_eq_zero_iff]
              intro ⟨h0, _⟩
              dsimp [d] at h0
              nlinarith
            have hkd_le_x0 : k * d ≤ x 0 := by
              have : x 1 ≤ d - 1 := by omega
              dsimp [d] at *; nlinarith
            have hsub : (x 0 - k * d) + k * d = x 0 := Nat.sub_add_cancel hkd_le_x0
            have ht_mem : t ∈ S := by
              refine Or.inr (Or.inr ⟨trivial, ?_⟩)
              rw [nsmul_vec2, degLex_vec2_le_iff]
              have hge_deg : k * m₁ + k * m₂ ≤ (x 0 - k * d) + x 1 := by
                dsimp [d] at *; nlinarith
              rcases lt_or_eq_of_le hge_deg with hlt | heq
              · exact Or.inl hlt
              · refine Or.inr ⟨heq, ?_⟩
                dsimp [d] at *; nlinarith
            have ht0 : t ≠ 0 := by
              intro h0
              have : t.degree = 0 := by rw [h0, map_zero]
              simp only [t, degree_vec2] at this
              dsimp [d] at *; nlinarith
            have hsum : x = s + t := by
              rw [eq_vec2 x]; simp only [s, t, vec2_add, vec2_inj]; omega
            rcases hnot_decomp s hs_mem t ht_mem hsum with h | h
            · exact hs0 h
            · exact ht0 h
          · have hx0_lt : x 0 < m₁ := by omega
            have hdeg_k1_1 : (k + 1) * (m₁ + m₂) + 1 ≤ x.degree := by
              by_contra! hlt
              have hdeg_eq : x 0 + x 1 = (k + 1) * m₁ + (k + 1) * m₂ := by nlinarith
              rw [eq_vec2 x, nsmul_vec2, degLex_vec2_lt_iff] at hk1_lt
              rcases hk1_lt with h1 | ⟨-, h2⟩ <;> nlinarith
            have hx_deg_ge : 2 * k * (m₁ + m₂) + 2 ≤ x.degree := by
              by_contra! hlt
              exact hx4 ⟨hdeg_k1_1, by omega, hx0_lt⟩
            let d := m₁ + m₂
            let s := vec2 0 (k * d + 1)
            let t := vec2 (x 0) (x 1 - (k * d + 1))
            have hs_mem : s ∈ S := Or.inr (Or.inr ⟨trivial, by
              rw [nsmul_vec2, degLex_vec2_le_iff]
              exact Or.inl (by dsimp [d]; nlinarith)⟩)
            have hs0 : s ≠ 0 := by simp [s]
            have hkd1_le_x1 : k * d + 1 ≤ x 1 := by
              dsimp [d] at *; nlinarith
            have hsub : (x 1 - (k * d + 1)) + (k * d + 1) = x 1 := Nat.sub_add_cancel hkd1_le_x1
            have ht_mem : t ∈ S := by
              refine Or.inr (Or.inr ⟨trivial, ?_⟩)
              rw [nsmul_vec2, degLex_vec2_le_iff]
              refine Or.inl ?_
              dsimp [d] at *; nlinarith
            have ht0 : t ≠ 0 := by
              intro h0
              have : t.degree = 0 := by rw [h0, map_zero]
              simp only [t, degree_vec2] at this
              dsimp [d] at *; nlinarith
            have hsum : x = s + t := by
              rw [eq_vec2 x]; simp only [s, t, vec2_add, vec2_inj]; omega
            rcases hnot_decomp s hs_mem t ht_mem hsum with h | h
            · exact hs0 h
            · exact ht0 h

/-- Theorem `thrmEmbedded` (minimal generating set): for `0 < k` and nonzero `m = (m₁, m₂)`,
the minimal generating set of `multEmbeddedSemigroup ⊤ degLex (vec2 m₁ m₂) k` is the disjoint
union of `multEmbeddedPiece1..4`. -/
theorem thm_thrmEmbedded_msg {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0) :
    msg (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 m₁ m₂) k) =
      multEmbeddedPiece1 m₁ m₂ ∪ multEmbeddedPiece2 m₁ m₂ k ∪
        multEmbeddedPiece3 m₁ m₂ k ∪ multEmbeddedPiece4 m₁ m₂ k :=
  Set.Subset.antisymm (msg_subset_piece hk hm0) (piece_subset_msg hk hm0)

private lemma finite_piece1 (m₁ m₂ : ℕ) : (multEmbeddedPiece1 m₁ m₂).Finite :=
  Set.finite_singleton _

private lemma ncard_piece1 (m₁ m₂ : ℕ) : (multEmbeddedPiece1 m₁ m₂).ncard = 1 :=
  Set.ncard_singleton _

private lemma finite_piece2 (m₁ m₂ k : ℕ) : (multEmbeddedPiece2 m₁ m₂ k).Finite :=
  ((hasFiniteInitialSegments_degLex ⊤).finite_initialSegment
    (f := (k + 1) • vec2 m₁ m₂) trivial).subset fun _ hx ↦ ⟨trivial, hx.2.le⟩

private lemma two_mul_ncard_piece2 {m₁ m₂ k : ℕ} (hm0 : vec2 m₁ m₂ ≠ 0) :
    2 * (multEmbeddedPiece2 m₁ m₂ k).ncard =
      (2 * k + 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 2 * m₁ - 2 ∧
      (k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 + k * m₁ + 1 ≤
        ((k + 1) * (m₁ + m₂)) * ((k + 1) * (m₁ + m₂) + 1) / 2 + (k + 1) * m₁ := by
  let mo := MonomialOrder.degLex (σ := Fin 2)
  let L₂ : Set (Fin 2 →₀ ℕ) := {x : Fin 2 →₀ ℕ | mo.toSyn x < mo.toSyn ((k + 1) • vec2 m₁ m₂)}
  let L₀ : Set (Fin 2 →₀ ℕ) := {x : Fin 2 →₀ ℕ | mo.toSyn x < mo.toSyn (k • vec2 m₁ m₂)}
  let L₁ : Set (Fin 2 →₀ ℕ) := insert (k • vec2 m₁ m₂) L₀
  have hfinL₂ : L₂.Finite :=
    ((hasFiniteInitialSegments_degLex ⊤).finite_initialSegment
      (f := (k + 1) • vec2 m₁ m₂) trivial).subset fun _ hx ↦ ⟨trivial, le_of_lt hx⟩
  have hlt_k : mo.toSyn (k • vec2 m₁ m₂) < mo.toSyn ((k + 1) • vec2 m₁ m₂) := by
    rw [add_nsmul, one_nsmul, map_add]
    exact lt_add_of_pos_right _ (zero_toSyn_lt hm0)
  have hsub : L₁ ⊆ L₂ := by
    rintro x (rfl | hx)
    · exact hlt_k
    · exact hx.trans hlt_k
  have hfinL₀ : L₀.Finite := hfinL₂.subset fun _ hx ↦ hsub (Or.inr hx)
  have hdiff : multEmbeddedPiece2 m₁ m₂ k = L₂ \ L₁ := by
    ext x
    simp only [mem_multEmbeddedPiece2, Set.mem_sdiff, Set.mem_ofPred_eq, L₂, L₁, L₀,
      Set.mem_insert_iff, not_or, not_lt]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun h ↦ h1.ne' (congrArg mo.toSyn h), h1.le⟩,
      fun ⟨h2, hne, h1⟩ ↦ ⟨lt_of_le_of_ne h1 (fun h ↦ hne (mo.toSyn.injective h).symm), h2⟩⟩
  have hL₂_card : L₂.ncard =
      ((k + 1) * (m₁ + m₂)) * ((k + 1) * (m₁ + m₂) + 1) / 2 + (k + 1) * m₁ := by
    have heq : (k + 1) • vec2 m₁ m₂ = vec2 ((k + 1) * m₁) ((k + 1) * m₂) := nsmul_vec2 _ _ _
    have hsum : (k + 1) * m₁ + (k + 1) * m₂ = (k + 1) * (m₁ + m₂) := by ring
    dsimp [L₂]
    rw [heq, ncard_lt_top_degLex_vec2, hsum]
  have hL₁_card : L₁.ncard = (k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 + k * m₁ + 1 := by
    have heq : k • vec2 m₁ m₂ = vec2 (k * m₁) (k * m₂) := nsmul_vec2 _ _ _
    have hsum : k * m₁ + k * m₂ = k * (m₁ + m₂) := by ring
    have hnot : k • vec2 m₁ m₂ ∉ L₀ := by simp [L₀]
    have hL₀_card : L₀.ncard = (k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 + k * m₁ := by
      dsimp [L₀]; rw [heq, ncard_lt_top_degLex_vec2, hsum]
    rw [Set.ncard_insert_of_notMem hnot hfinL₀, hL₀_card]
  have hL₁_le_L₂ : L₁.ncard ≤ L₂.ncard := Set.ncard_le_ncard hsub hfinL₂
  have hpart := Set.ncard_sdiff_add_ncard_of_subset hsub hfinL₂
  rw [← hdiff] at hpart
  have hev1 : 2 * (((k + 1) * (m₁ + m₂)) * ((k + 1) * (m₁ + m₂) + 1) / 2) =
      ((k + 1) * (m₁ + m₂)) * ((k + 1) * (m₁ + m₂) + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
  have hev2 : 2 * ((k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2) =
      (k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
  rw [hL₂_card, hL₁_card] at hpart hL₁_le_L₂
  refine ⟨?_, hL₁_le_L₂⟩
  have hm_sum : 0 < m₁ + m₂ := by
    have := mt vec2_eq_zero_iff.mpr hm0
    omega
  have h2_ge : 2 ≤ (2 * k + 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 2 * m₁ := by nlinarith
  zify [h2_ge]
  have hpart_z : ((multEmbeddedPiece2 m₁ m₂ k).ncard : ℤ) +
      (((k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 + k * m₁ + 1 : ℕ) : ℤ) =
      ((((k + 1) * (m₁ + m₂)) * ((k + 1) * (m₁ + m₂) + 1) / 2 + (k + 1) * m₁ : ℕ) : ℤ) := by
    exact_mod_cast hpart
  have hev1_z : (2 : ℤ) * ((((k + 1) * (m₁ + m₂)) * ((k + 1) * (m₁ + m₂) + 1) / 2 : ℕ) : ℤ) =
      ((k + 1) * (m₁ + m₂) : ℤ) * (((k + 1) * (m₁ + m₂) : ℤ) + 1) := by exact_mod_cast hev1
  have hev2_z : (2 : ℤ) * (((k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 : ℕ) : ℤ) =
      (k * (m₁ + m₂) : ℤ) * ((k * (m₁ + m₂) : ℤ) + 1) := by exact_mod_cast hev2
  push_cast at hpart_z ⊢
  linarith [hev1_z, hev2_z, show ((2 * k + 1 : ℤ) * ((m₁ : ℤ) + m₂) ^ 2 + (m₁ + m₂) + 2 * m₁ - 2) =
    ((k + 1) * (m₁ + m₂) * ((k + 1) * (m₁ + m₂) + 1) + 2 * (k + 1) * m₁) -
    (k * (m₁ + m₂) * (k * (m₁ + m₂) + 1) + 2 * k * m₁ + 2) by ring]

private lemma finite_and_ncard_piece3 {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0) :
    (multEmbeddedPiece3 m₁ m₂ k).Finite ∧
      (multEmbeddedPiece3 m₁ m₂ k).ncard = m₂ * (k - 1) * (m₁ + m₂) := by
  have hm_sum : 0 < m₁ + m₂ := by
    have := mt vec2_eq_zero_iff.mpr hm0
    omega
  let F : Finset (ℕ × ℕ) :=
    Finset.Ico ((k + 1) * (m₁ + m₂)) (2 * k * (m₁ + m₂)) ×ˢ Finset.range m₂
  let φ : ℕ × ℕ → Fin 2 →₀ ℕ := fun q ↦ vec2 (q.1 - q.2) q.2
  have himg : φ '' (F : Set (ℕ × ℕ)) = multEmbeddedPiece3 m₁ m₂ k := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, F, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_range, mem_multEmbeddedPiece3]
    constructor
    · rintro ⟨⟨s, b⟩, ⟨⟨hs1, hs2⟩, hb⟩, rfl⟩
      have hbs : b ≤ s := by nlinarith
      simp only [φ, degree_vec2, vec2_apply_one]
      exact ⟨by omega, by omega, hb⟩
    · rintro ⟨hx1, hx2, hx3⟩
      have hpos : 1 ≤ 2 * k * (m₁ + m₂) := by nlinarith
      refine ⟨(x.degree, x 1), ⟨⟨hx1, by omega⟩, hx3⟩, ?_⟩
      have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
      conv_rhs => rw [eq_vec2 x]
      simp only [φ, vec2_inj]
      exact ⟨by omega, trivial⟩
  have hinj : Set.InjOn φ (F : Set (ℕ × ℕ)) := by
    rintro ⟨s₁, b₁⟩ h₁ ⟨s₂, b₂⟩ h₂ hEq
    simp only [Finset.mem_coe, F, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h₁ h₂
    simp only [φ, vec2_inj] at hEq
    have hb₁ : b₁ ≤ s₁ := by nlinarith
    have hb₂ : b₂ ≤ s₂ := by nlinarith
    exact Prod.ext (by omega) hEq.2
  refine ⟨himg ▸ (F.finite_toSet.image φ), ?_⟩
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_product, Nat.card_Ico,
    Finset.card_range]
  have hsub : 2 * k * (m₁ + m₂) - (k + 1) * (m₁ + m₂) = (k - 1) * (m₁ + m₂) := by
    have hle : (k + 1) * (m₁ + m₂) ≤ 2 * k * (m₁ + m₂) := by nlinarith
    zify [hle, hk]
    ring
  rw [hsub]
  ring

private lemma finite_and_ncard_piece4 {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0) :
    (multEmbeddedPiece4 m₁ m₂ k).Finite ∧
      (multEmbeddedPiece4 m₁ m₂ k).ncard = m₁ * ((k - 1) * (m₁ + m₂) + 1) := by
  have hm_sum : 0 < m₁ + m₂ := by
    have := mt vec2_eq_zero_iff.mpr hm0
    omega
  let F : Finset (ℕ × ℕ) :=
    Finset.Ico ((k + 1) * (m₁ + m₂) + 1) (2 * k * (m₁ + m₂) + 2) ×ˢ Finset.range m₁
  let φ : ℕ × ℕ → Fin 2 →₀ ℕ := fun q ↦ vec2 q.2 (q.1 - q.2)
  have himg : φ '' (F : Set (ℕ × ℕ)) = multEmbeddedPiece4 m₁ m₂ k := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, F, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_range, mem_multEmbeddedPiece4]
    constructor
    · rintro ⟨⟨s, a⟩, ⟨⟨hs1, hs2⟩, ha⟩, rfl⟩
      have has : a ≤ s := by nlinarith
      simp only [φ, degree_vec2, vec2_apply_zero]
      exact ⟨by omega, by omega, ha⟩
    · rintro ⟨hx1, hx2, hx3⟩
      refine ⟨(x.degree, x 0), ⟨⟨hx1, by omega⟩, hx3⟩, ?_⟩
      have hx_sum : x 0 + x 1 = x.degree := by rw [← degree_vec2, ← eq_vec2 x]
      conv_rhs => rw [eq_vec2 x]
      simp only [φ, vec2_inj]
      exact ⟨trivial, by omega⟩
  have hinj : Set.InjOn φ (F : Set (ℕ × ℕ)) := by
    rintro ⟨s₁, a₁⟩ h₁ ⟨s₂, a₂⟩ h₂ hEq
    simp only [Finset.mem_coe, F, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h₁ h₂
    simp only [φ, vec2_inj] at hEq
    have ha₁ : a₁ ≤ s₁ := by nlinarith
    have ha₂ : a₂ ≤ s₂ := by nlinarith
    exact Prod.ext (by omega) hEq.1
  refine ⟨himg ▸ (F.finite_toSet.image φ), ?_⟩
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_product, Nat.card_Ico,
    Finset.card_range]
  have hsub : 2 * k * (m₁ + m₂) + 2 - ((k + 1) * (m₁ + m₂) + 1) = (k - 1) * (m₁ + m₂) + 1 := by
    have hle : (k + 1) * (m₁ + m₂) + 1 ≤ 2 * k * (m₁ + m₂) + 2 := by nlinarith
    zify [hle, hk]
    ring
  rw [hsub]
  ring

private lemma two_mul_embeddingDim_multEmbedded {m₁ m₂ k : ℕ} (hk : 0 < k)
    (hm0 : vec2 m₁ m₂ ≠ 0) :
    2 * embeddingDim
        (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 m₁ m₂) k) =
      (4 * k - 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 4 * m₁ := by
  rw [embeddingDim_def, thm_thrmEmbedded_msg hk hm0]
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := thm_thrmEmbedded_pairwise_disjoint hk hm0
  have hf1 := finite_piece1 m₁ m₂
  have hf2 := finite_piece2 m₁ m₂ k
  obtain ⟨hf3, hc3⟩ := finite_and_ncard_piece3 hk hm0
  obtain ⟨hf4, hc4⟩ := finite_and_ncard_piece4 hk hm0
  have hd12_3 : Disjoint (multEmbeddedPiece1 m₁ m₂ ∪ multEmbeddedPiece2 m₁ m₂ k)
      (multEmbeddedPiece3 m₁ m₂ k) := Disjoint.union_left hd13 hd23
  have hd123_4 : Disjoint (multEmbeddedPiece1 m₁ m₂ ∪ multEmbeddedPiece2 m₁ m₂ k ∪
      multEmbeddedPiece3 m₁ m₂ k) (multEmbeddedPiece4 m₁ m₂ k) :=
    Disjoint.union_left (Disjoint.union_left hd14 hd24) hd34
  rw [Set.ncard_union_eq hd123_4 ((hf1.union hf2).union hf3) hf4,
    Set.ncard_union_eq hd12_3 (hf1.union hf2) hf3,
    Set.ncard_union_eq hd12 hf1 hf2,
    ncard_piece1, hc3, hc4]
  obtain ⟨hc2, _⟩ := two_mul_ncard_piece2 (k := k) hm0
  have hm_sum : 0 < m₁ + m₂ := by
    have := mt vec2_eq_zero_iff.mpr hm0
    omega
  have h2_ge : 2 ≤ (2 * k + 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 2 * m₁ := by nlinarith
  zify [h2_ge, hk, show 1 ≤ 4 * k by omega]
  have hc2_z : (2 : ℤ) * ((multEmbeddedPiece2 m₁ m₂ k).ncard : ℤ) =
      ((2 * (k : ℤ) + 1) * ((m₁ : ℤ) + m₂) ^ 2 + (m₁ + m₂) + 2 * m₁ - 2) := by
    exact_mod_cast hc2
  linarith [hc2_z]

/-- Theorem `thrmEmbedded` (embedding dimension formula): for `0 < k` and nonzero `m = (m₁, m₂)`,
the embedding dimension of `multEmbeddedSemigroup ⊤ degLex (vec2 m₁ m₂) k` equals
`((4 * k - 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 4 * m₁) / 2`. -/
theorem thm_thrmEmbedded_embeddingDim {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0) :
    embeddingDim (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 m₁ m₂) k) =
      ((4 * k - 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 4 * m₁) / 2 := by
  rw [← two_mul_embeddingDim_multEmbedded hk hm0, Nat.mul_div_right _ (by decide)]

end TheoremEmbedded

/-! ### Generalized and Extended Wilf Conjectures for mult-embedded `ℕ²`-semigroups -/

section WilfCorollariesAndExample

private lemma wilf_case_zero_one {k : ℕ} (hk2 : 2 ≤ k) :
    SatisfiesGeneralizedWilf
      (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 0 1) k) := by
  let mo := MonomialOrder.degLex (σ := Fin 2)
  let m := vec2 0 1
  let S := multEmbeddedSemigroup ⊤ mo m k
  have hm0 : m ≠ 0 := by simp [m]
  have hk : 0 < k := by omega
  have hS : IsConeSemigroup ⊤ S :=
    isConeSemigroup_multEmbeddedSemigroup (hasFiniteInitialSegments_degLex ⊤) trivial k
  let L : Set (Fin 2 →₀ ℕ) := {x : Fin 2 →₀ ℕ | mo.toSyn x < mo.toSyn (vec2 0 k)}
  have hfinL : L.Finite :=
    ((hasFiniteInitialSegments_degLex ⊤).finite_initialSegment (f := vec2 0 k) trivial).subset
      fun _ hx ↦ ⟨trivial, hx.le⟩
  have hkm1_memL : vec2 0 (k - 1) ∈ L := by
    dsimp [L]; rw [degLex_vec2_lt_iff]; exact Or.inl (by omega)
  have hkm1_memS : vec2 0 (k - 1) ∈ S := by
    rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk]
    exact Or.inl ⟨k - 1, by omega, by simp [m]⟩
  have hγ_sub : gapDominatedSet S ⊆ L \ {vec2 0 (k - 1)} := by
    intro x hx
    rw [mem_gapDominatedSet] at hx
    obtain ⟨h, hh, hxh⟩ := hx
    have hh_lt : mo.toSyn h < mo.toSyn (vec2 0 k) := by
      by_contra! hle
      exact hh.2 (Or.inr (Or.inr ⟨trivial, by simpa [m, nsmul_vec2] using hle⟩))
    have hxh_syn : mo.toSyn x < mo.toSyn (vec2 0 k) :=
      lt_of_le_of_lt (mo.toSyn_monotone hxh) hh_lt
    refine ⟨hxh_syn, fun hxeq ↦ ?_⟩
    subst hxeq
    have hh1 : k - 1 ≤ h 1 := by simpa using hxh 1
    rw [eq_vec2 h, degLex_vec2_lt_iff] at hh_lt
    have hh_eq : h = vec2 0 (k - 1) := by
      rw [eq_vec2 h, vec2_inj]
      rcases hh_lt with hlt | ⟨-, hneg⟩ <;> omega
    exact hh.2 (hh_eq ▸ hkm1_memS)
  have hL_card : L.ncard = k * (k + 1) / 2 := by
    dsimp [L]; rw [ncard_lt_top_degLex_vec2 0 k, zero_add, add_zero]
  have hpart := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hkm1_memL) hfinL
  rw [Set.ncard_singleton] at hpart
  have hγ_le : gapDominatedCount S ≤ k * (k + 1) / 2 - 1 := by
    rw [gapDominatedCount_def]
    exact (Set.ncard_le_ncard hγ_sub hfinL.sdiff).trans (by omega)
  let φ : ℕ → Fin 2 →₀ ℕ := fun j ↦ vec2 0 j
  have hφ_sub : φ '' (Finset.range (k - 1) : Set ℕ) ⊆ gapDominatedSemigroupSet S := by
    rintro _ ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hj
    dsimp [φ]
    rw [mem_gapDominatedSemigroupSet, mem_gapDominatedSet]
    refine ⟨⟨vec2 1 j, mem_gaps.mpr ⟨trivial, ?_⟩, vec2_le_vec2.mpr ⟨by omega, le_rfl⟩⟩, ?_⟩
    · intro hmem
      dsimp [S] at hmem
      rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hmem
      rcases hmem with ⟨q, -, hq⟩ | ⟨-, hle⟩
      · have := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hq
        simp [m] at this
      · dsimp [m] at hle
        rw [nsmul_vec2, mul_zero, mul_one, degLex_vec2_le_iff] at hle
        omega
    · dsimp [S]
      rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk]
      exact Or.inl ⟨j, by omega, by simp [m]⟩
  have hφ_inj : Set.InjOn φ (Finset.range (k - 1) : Set ℕ) := fun j₁ _ j₂ _ h ↦ by
    simpa [φ, vec2_inj] using h
  have hν_ge : k - 1 ≤ gapDominatedSemigroupCount S := by
    rw [gapDominatedSemigroupCount_def, ← Finset.card_range (k - 1), ← Set.ncard_coe_finset,
      ← hφ_inj.ncard_image]
    exact Set.ncard_le_ncard hφ_sub (finite_gapDominatedSemigroupSet hS)
  have he_eq : embeddingDim S = 2 * k := by
    have h2 : 2 * embeddingDim S = (4 * k - 1) * (0 + 1) ^ 2 + (0 + 1) + 4 * 0 :=
      two_mul_embeddingDim_multEmbedded hk hm0
    have hrhs : (4 * k - 1) * (0 + 1) ^ 2 + (0 + 1) + 4 * 0 = 4 * k := by omega
    rw [hrhs] at h2
    omega
  rw [satisfiesGeneralizedWilf_def, he_eq]
  have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h2γ_le : 2 * gapDominatedCount S ≤ k * (k + 1) - 2 := by omega
  have hpoly : k * (k + 1) - 2 ≤ (k - 1) * (2 * k) := by
    rcases Nat.exists_eq_add_of_le' hk2 with ⟨k', rfl⟩
    rw [show k' + 2 - 1 = k' + 1 by omega]
    have hle : (k' + 2) * (k' + 2 + 1) ≤ (k' + 1) * (2 * (k' + 2)) + 2 := by nlinarith
    omega
  exact h2γ_le.trans (hpoly.trans (Nat.mul_le_mul_right (2 * k) hν_ge))

private lemma wilf_case_general {m₁ m₂ k : ℕ} (hk : 0 < k) (hm0 : vec2 m₁ m₂ ≠ 0)
    (hnot01 : ¬ (m₁ = 0 ∧ m₂ = 1)) :
    SatisfiesGeneralizedWilf
      (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 m₁ m₂) k) := by
  let mo := MonomialOrder.degLex (σ := Fin 2)
  let m := vec2 m₁ m₂
  let S := multEmbeddedSemigroup ⊤ mo m k
  have hm_sum : 0 < m₁ + m₂ := vec2_sum_pos hm0
  have hS : IsConeSemigroup ⊤ S :=
    isConeSemigroup_multEmbeddedSemigroup (hasFiniteInitialSegments_degLex ⊤) trivial k
  let L : Set (Fin 2 →₀ ℕ) := {x : Fin 2 →₀ ℕ | mo.toSyn x < mo.toSyn (k • m)}
  have hfinL : L.Finite :=
    ((hasFiniteInitialSegments_degLex ⊤).finite_initialSegment (f := k • m) trivial).subset
      fun _ hx ↦ ⟨trivial, hx.le⟩
  have hγ_sub : gapDominatedSet S ⊆ L := by
    intro x hx
    rw [mem_gapDominatedSet] at hx
    obtain ⟨h, hh, hxh⟩ := hx
    have hh_lt : mo.toSyn h < mo.toSyn (k • m) := by
      by_contra! hle
      exact hh.2 (Or.inr (Or.inr ⟨trivial, hle⟩))
    exact lt_of_le_of_lt (mo.toSyn_monotone hxh) hh_lt
  have hγ_le : gapDominatedCount S ≤
      (k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 + k * m₁ := by
    rw [gapDominatedCount_def]
    refine (Set.ncard_le_ncard hγ_sub hfinL).trans ?_
    dsimp [L]
    rw [show k • m = vec2 (k * m₁) (k * m₂) by simp [m, nsmul_vec2], ncard_lt_top_degLex_vec2,
      show k * m₁ + k * m₂ = k * (m₁ + m₂) by ring]
  let φ : ℕ → Fin 2 →₀ ℕ := fun j ↦ j • m
  have hφ_sub : φ '' (Finset.range k : Set ℕ) ⊆ gapDominatedSemigroupSet S := by
    rintro _ ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hj
    dsimp [φ]
    have hjS : j • m ∈ S :=
      (mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk).mpr (Or.inl ⟨j, hj, rfl⟩)
    rw [mem_gapDominatedSemigroupSet, mem_gapDominatedSet]
    refine ⟨?_, hjS⟩
    by_cases hm1 : m₁ = 0
    · have hm2 : 2 ≤ m₂ := by omega
      refine ⟨vec2 1 (j * m₂), mem_gaps.mpr ⟨trivial, ?_⟩, ?_⟩
      · intro hmem
        dsimp [S] at hmem
        rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hmem
        rcases hmem with ⟨q, -, hq⟩ | ⟨-, hle⟩
        · have := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hq
          simp [m, hm1] at this
        · dsimp [m] at hle
          rw [nsmul_vec2, degLex_vec2_le_iff] at hle
          rcases hle with hlt | ⟨heq, -⟩ <;> nlinarith
      · dsimp [m]
        rw [hm1, nsmul_vec2, mul_zero, vec2_le_vec2]
        exact ⟨by omega, le_rfl⟩
    · by_cases hsum2 : 2 ≤ m₁ + m₂
      · refine ⟨vec2 (j * m₁) (j * m₂ + 1), mem_gaps.mpr ⟨trivial, ?_⟩, ?_⟩
        · intro hmem
          dsimp [S] at hmem
          rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hmem
          rcases hmem with ⟨q, -, hq⟩ | ⟨-, hle⟩
          · have h0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hq
            have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hq
            simp only [m, nsmul_vec2, vec2_apply_zero, vec2_apply_one] at h0 h1
            have hjq : j = q := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm1) h0
            rw [hjq] at h1
            omega
          · dsimp [m] at hle
            rw [nsmul_vec2, degLex_vec2_le_iff] at hle
            rcases hle with hlt | ⟨heq, -⟩ <;> nlinarith
        · dsimp [m]
          rw [nsmul_vec2, vec2_le_vec2]
          exact ⟨le_rfl, by omega⟩
      · have hm1_eq : m₁ = 1 := by omega
        have hm2_eq : m₂ = 0 := by omega
        refine ⟨vec2 j 1, mem_gaps.mpr ⟨trivial, ?_⟩, ?_⟩
        · intro hmem
          dsimp [S] at hmem
          rw [mem_multEmbeddedSemigroup_of_pos (C := ⊤) trivial hk] at hmem
          rcases hmem with ⟨q, -, hq⟩ | ⟨-, hle⟩
          · have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hq
            simp [m, hm2_eq] at h1
          · dsimp [m] at hle
            rw [hm1_eq, hm2_eq, nsmul_vec2, mul_one, mul_zero, degLex_vec2_le_iff] at hle
            rcases hle with hlt | ⟨heq, hfst⟩ <;> omega
        · dsimp [m]
          rw [hm1_eq, hm2_eq, nsmul_vec2, mul_one, mul_zero, vec2_le_vec2]
          exact ⟨le_rfl, by omega⟩
  have hφ_inj : Set.InjOn φ (Finset.range k : Set ℕ) := fun j₁ _ j₂ _ h ↦ by
    dsimp [φ] at h
    by_cases hm1 : m₁ = 0
    · have hm2 : 0 < m₂ := by omega
      have h1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) h
      simp only [m, nsmul_vec2, vec2_apply_one] at h1
      exact mul_left_injective₀ hm2.ne' h1
    · have h0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h
      simp only [m, nsmul_vec2, vec2_apply_zero] at h0
      exact mul_left_injective₀ hm1 h0
  have hν_ge : k ≤ gapDominatedSemigroupCount S := by
    rw [gapDominatedSemigroupCount_def, ← Finset.card_range k, ← Set.ncard_coe_finset,
      ← hφ_inj.ncard_image]
    exact Set.ncard_le_ncard hφ_sub (finite_gapDominatedSemigroupSet hS)
  have h2γ : 4 * gapDominatedCount S ≤
      2 * (k * (m₁ + m₂) * (k * (m₁ + m₂) + 1) + 2 * k * m₁) := by
    have hev : 2 * ((k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2) =
        k * (m₁ + m₂) * (k * (m₁ + m₂) + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
    have hmul := Nat.mul_le_mul_left 4 hγ_le
    have hrhs : 4 * ((k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 + k * m₁) =
        2 * (k * (m₁ + m₂) * (k * (m₁ + m₂) + 1) + 2 * k * m₁) := by
      calc
        4 * ((k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2 + k * m₁)
            = 2 * (2 * ((k * (m₁ + m₂)) * (k * (m₁ + m₂) + 1) / 2)) + 4 * (k * m₁) := by ring
        _ = 2 * (k * (m₁ + m₂) * (k * (m₁ + m₂) + 1)) + 4 * (k * m₁) := by rw [hev]
        _ = 2 * (k * (m₁ + m₂) * (k * (m₁ + m₂) + 1) + 2 * k * m₁) := by ring
    omega
  have h2e := two_mul_embeddingDim_multEmbedded hk hm0
  have hpoly : 2 * (k * (m₁ + m₂) * (k * (m₁ + m₂) + 1) + 2 * k * m₁) ≤
      k * ((4 * k - 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 4 * m₁) := by
    set k' := k - 1
    set d' := m₁ + m₂ - 1
    have hk_eq : k = k' + 1 := by omega
    have hd_eq : m₁ + m₂ = d' + 1 := by omega
    rw [hk_eq, show 4 * (k' + 1) - 1 = 4 * k' + 3 by omega, hd_eq]
    have hid :
        2 * ((k' + 1) * (d' + 1) * ((k' + 1) * (d' + 1) + 1) + 2 * (k' + 1) * m₁) +
            (k' + 1) * (d' + 1) * (2 * k' * d' + 2 * k' + d') =
          (k' + 1) * ((4 * k' + 3) * (d' + 1) ^ 2 + (d' + 1) + 4 * m₁) := by
      ring
    linarith [hid, Nat.zero_le ((k' + 1) * (d' + 1) * (2 * k' * d' + 2 * k' + d'))]
  rw [satisfiesGeneralizedWilf_def]
  have h2_le : 2 * (2 * gapDominatedCount S) ≤ 2 * (k * embeddingDim S) := by
    calc
      2 * (2 * gapDominatedCount S) = 4 * gapDominatedCount S := by ring
      _ ≤ 2 * (k * (m₁ + m₂) * (k * (m₁ + m₂) + 1) + 2 * k * m₁) := h2γ
      _ ≤ k * ((4 * k - 1) * (m₁ + m₂) ^ 2 + (m₁ + m₂) + 4 * m₁) := hpoly
      _ = k * (2 * embeddingDim S) := by rw [← h2e]
      _ = 2 * (k * embeddingDim S) := by ring
  have hle_ke : 2 * gapDominatedCount S ≤ k * embeddingDim S := by omega
  exact hle_ke.trans (Nat.mul_le_mul_right _ hν_ge)

/-- Corollary (Section 5 of `arXiv:2409.06376`): every mult-embedded `ℕ²`-semigroup ordered by
`degLex` satisfies both the Generalized Wilf Conjecture and the Extended Wilf Conjecture. -/
theorem coro_multEmbedded_wilf {S : AddSubmonoid (Fin 2 →₀ ℕ)}
    (hS : IsMultEmbeddedConeSemigroup ⊤ S (MonomialOrder.degLex (σ := Fin 2))) :
    SatisfiesGeneralizedWilf S ∧
      SatisfiesExtendedWilf ⊤ S (MonomialOrder.degLex (σ := Fin 2)) := by
  obtain ⟨m, k, _, hm0, hk, rfl⟩ := hS
  have hcone : IsConeSemigroup ⊤
      (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) m k) :=
    isConeSemigroup_multEmbeddedSemigroup (hasFiniteInitialSegments_degLex ⊤) trivial k
  have hm0' : vec2 (m 0) (m 1) ≠ 0 := by rwa [← eq_vec2 m]
  have hGW : SatisfiesGeneralizedWilf
      (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) m k) := by
    rw [eq_vec2 m]
    by_cases h01 : m 0 = 0 ∧ m 1 = 1
    · by_cases hk1 : k = 1
      · have htop : multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2))
            (vec2 (m 0) (m 1)) k = ⊤ := by
          rw [h01.1, h01.2, hk1, multEmbeddedSemigroup_one]
          ext x
          simp only [mem_ordinarySemigroup, AddSubmonoid.mem_top, iff_true]
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · refine Or.inr ⟨trivial, ?_⟩
            rw [eq_vec2 x, degLex_vec2_le_iff]
            have hx_pos : 0 < x 0 + x 1 := by
              by_contra h0
              exact hx0 (eq_vec2 x ▸ vec2_eq_zero_iff.mpr ⟨by omega, by omega⟩)
            by_cases hdeg1 : x 0 + x 1 = 1
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inl (by omega)
        rw [htop]
        exact satisfiesGeneralizedWilf_top
      · rw [h01.1, h01.2]
        exact wilf_case_zero_one (by omega)
    · exact wilf_case_general hk hm0' h01
  exact ⟨hGW, hGW.satisfiesExtendedWilf (by decide) _ (hasFiniteInitialSegments_degLex ⊤) hcone⟩

/-- Section 5 example: for `m = (4, 2)` and `k = 3`, the mult-embedded `ℕ²`-semigroup under
`degLex` has embedding dimension `209`. -/
theorem example_multEmbedded_4_2 :
    embeddingDim (multEmbeddedSemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 4 2) 3) =
      209 := by
  rw [thm_thrmEmbedded_embeddingDim (by decide) (by simp)]
  decide

end WilfCorollariesAndExample

end Papers.arxiv_2409_06376
