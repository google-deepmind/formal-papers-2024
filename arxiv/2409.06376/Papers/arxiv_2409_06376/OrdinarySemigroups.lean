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
# Section 4: Ordinary `C`-Semigroups, Generator Bounds, and Wilf Conjectures

This module formalizes Section 4 of Rosales, Tapia-Ramos, and
Vigneron-Tenorio, *A computational approach to the study of finite-complement submonids of an
affine cone* (`arXiv:2409.06376`), proved completely under standard Lean axioms.

## Main declarations

- `prop_ordinary_genus_lt_embeddingDim`: every ordinary `C`-semigroup in a nontrivial affine
  integer cone satisfies `genus C S < embeddingDim S`.
- `lemma_satu_arf`, `prop_ordinary_saturated`, `coro_ordinary_arf`: saturated `C`-semigroups are
  Arf, and every ordinary `C`-semigroup is saturated and hence Arf.
- `erratum_upperboundMSG_one_ray`, `lemma_upperboundMSG`, `lemma_lowerboundMSG`: counterexample
  showing Lemma `upperboundMSG` fails when `C` has a single extremal ray, sharp repair requiring
  at least two extremal rays, and the lower weight criterion `lowerboundMSG` for minimal
  generators.
- `prop_propOR0_msg`, `prop_propOR0_embeddingDim`: minimal generating set and embedding dimension
  `c₂ * (3 * c₂ + 1) / 2` for ordinary `ℕ²`-semigroups under `degLex` with conductor `(0, c₂)`.
- `prop_propOr2_intervals_disjoint`, `prop_propOr2_msg_eq_four_parts`,
  `prop_propOr2_four_parts_pairwiseDisjoint`, `prop_propOr2_msg`, `prop_propOr2_embeddingDim`,
  `remark_e_coincide`, `embeddingDim_ordinary_top_degLex`: disjoint `degLex`-interval and
  four-part degree decomposition of `msg(S_c)` when `c₁ ≠ 0`, the closed embedding dimension
  formula `(3 * (c₁ + c₂) ^ 2 + (c₁ + c₂) + 4 * c₁) / 2`, coincidence at `c₁ = 0`, and unified
  `ℕ²` formula.
- `prop_propAUX`, `coro_coroORWilf`, `example_ordinary_7_3`, `example_ordinary_7_3_msg`:
  implication from Generalized Wilf to Extended Wilf on `ℕ^p`, verification of both Wilf
  conjectures for every ordinary `ℕ²`-semigroup under `degLex`, and the `(7, 3)` example.
-/

public section

namespace Papers.arxiv_2409_06376

open ConeSemigroup

/-! ### Genus strictly less than embedding dimension for ordinary `C`-semigroups -/

section GenusAndEmbeddingDim

private lemma ordinary_mem_of_frobenius_lt {p : ℕ} {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hord : IsOrdinaryConeSemigroup C S m) (hF : HasFrobenius C S) :
    ∀ x ∈ S, x ≠ 0 → m.toSyn (frobenius C S m) < m.toSyn x := by
  obtain ⟨c, -, rfl⟩ := hord.ordinarySemigroup
  intro x hx hx0
  rcases mem_ordinarySemigroup.mp hx with rfl | ⟨-, hcx⟩
  · exact (hx0 rfl).elim
  · have hf_gap := frobenius_mem_gaps (m := m) hF
    have hfc : m.toSyn (frobenius C (ordinarySemigroup C m c) m) < m.toSyn c := by
      by_contra! hle
      exact hf_gap.2 (mem_ordinarySemigroup.mpr (Or.inr ⟨hf_gap.1, hle⟩))
    exact lt_of_lt_of_le hfc hcx

private lemma adjoinFrobenius_eq_ordinary {p : ℕ} {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hord : IsOrdinaryConeSemigroup C S m) (hF : HasFrobenius C S) :
    adjoinSpecialGap (frobenius_mem_specialGaps (m := m) hF) =
      ordinarySemigroup C m (frobenius C S m) := by
  ext x
  rw [mem_adjoinSpecialGap, mem_ordinarySemigroup]
  constructor
  · rintro (rfl | hxS)
    · exact Or.inr ⟨frobenius_mem_cone hF, le_rfl⟩
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨hord.isConeSemigroup.le hxS,
          (ordinary_mem_of_frobenius_lt hord hF x hxS hx0).le⟩
  · rintro (rfl | ⟨hxC, hfx⟩)
    · exact Or.inr S.zero_mem
    · rcases eq_or_lt_of_le hfx with heq | hlt
      · exact Or.inl (m.toSyn.injective heq).symm
      · exact Or.inr (mem_of_frobenius_lt hF hxC hlt)

private lemma ne_zero_of_two_nsmul_eq_zero {p : ℕ} {x : Fin p →₀ ℕ} (hx : x ≠ 0) :
    2 • x ≠ 0 := by
  intro h0
  apply hx
  rw [two_nsmul, add_eq_zero] at h0
  exact h0.1

private lemma prop_ordinary_genus_lt_embeddingDim_aux :
    ∀ n : ℕ, ∀ {p : ℕ} {C S : AddSubmonoid (Fin p →₀ ℕ)},
      [IsAffineIntegerCone C] → C ≠ ⊥ → ∀ m : MonomialOrder (Fin p),
        IsOrdinaryConeSemigroup C S m → genus C S = n → genus C S < embeddingDim S
  | 0, _, C, S, _, hCne, _, hord, hgen => by
    have hSC : S = C := (genus_eq_zero_iff hord.isConeSemigroup).mp hgen
    subst hSC
    rw [hgen]
    exact (embeddingDim_pos_iff IsAffineIntegerCone.fg).mpr hCne
  | n + 1, p, C, S, _, hCne, m, hord, hgen => by
    have hS : IsConeSemigroup C S := hord.isConeSemigroup
    have hF : HasFrobenius C S := hasFrobenius_iff_genus_pos.mpr ⟨hS, by omega⟩
    let f : Fin p →₀ ℕ := frobenius C S m
    have hf_sg := frobenius_mem_specialGaps (m := m) hF
    let S' : AddSubmonoid (Fin p →₀ ℕ) := adjoinSpecialGap hf_sg
    have hS'C : IsConeSemigroup C S' := hS.adjoinSpecialGap hf_sg
    have hS'_ord_eq : S' = ordinarySemigroup C m f := adjoinFrobenius_eq_ordinary hord hF
    have hord' : IsOrdinaryConeSemigroup C S' m :=
      (isOrdinaryConeSemigroup_def C S' m).mpr ⟨hS'C, f, frobenius_mem_cone hF, hS'_ord_eq⟩
    have hgen' : genus C S' = n := by
      rw [genus_adjoinSpecialGap hS hf_sg, hgen]
      omega
    have ih := prop_ordinary_genus_lt_embeddingDim_aux n hCne m hord' hgen'
    have hS'_ne : S' ≠ ⊥ := fun hbot ↦ by
      have hf0 : f ∈ (⊥ : AddSubmonoid (Fin p →₀ ℕ)) :=
        hbot ▸ (mem_adjoinSpecialGap hf_sg).mpr (Or.inl rfl)
      exact frobenius_ne_zero hF (AddSubmonoid.mem_bot.mp hf0)
    have hf_mult : multiplicity S' m = f := by
      rw [hS'_ord_eq]
      exact multiplicity_ordinarySemigroup (frobenius_mem_cone hF) (frobenius_ne_zero hF)
    have hf_msg' : f ∈ msg S' := hf_mult ▸ multiplicity_mem_msg hS'_ne
    have hS_eq : S = eraseGenerator S' hf_msg' := by
      ext x
      rw [mem_eraseGenerator, mem_adjoinSpecialGap hf_sg]
      constructor
      · intro hxS
        exact ⟨Or.inr hxS, fun hxf ↦ by
          have hfS : f ∈ S := hxf ▸ hxS
          exact (frobenius_mem_gaps (m := m) hF).2 hfS⟩
      · rintro ⟨rfl | hxS, hne⟩
        · exact (hne rfl).elim
        · exact hxS
    have h2fS : 2 • f ∈ S := hf_sg.2.1
    have h2f0 : 2 • f ≠ 0 := ne_zero_of_two_nsmul_eq_zero (frobenius_ne_zero hF)
    have hSne : S ≠ ⊥ := fun hbot ↦ h2f0 (AddSubmonoid.mem_bot.mp (hbot ▸ h2fS))
    let r : Fin p →₀ ℕ := multiplicity S m
    have hrS : r ∈ S := multiplicity_mem hSne
    have hr0 : r ≠ 0 := multiplicity_ne_zero hSne
    have hfrS : f + r ∈ S := hf_sg.2.2 r hrS hr0
    have hfr0 : f + r ≠ 0 := fun h0 ↦ hr0 (add_eq_zero.mp h0).2
    have hlt_fr : m.toSyn f < m.toSyn r := ordinary_mem_of_frobenius_lt hord hF r hrS hr0
    have h2f_msg : 2 • f ∈ msg S := by
      refine mem_msg.mpr ⟨h2fS, h2f0, fun y hy z hz hsum ↦ ?_⟩
      by_contra! hne
      have hlt_y : m.toSyn f < m.toSyn y := ordinary_mem_of_frobenius_lt hord hF y hy hne.1
      have hlt_z : m.toSyn f < m.toSyn z := ordinary_mem_of_frobenius_lt hord hF z hz hne.2
      have hlt_sum : m.toSyn (2 • f) < m.toSyn (y + z) := by
        rw [two_nsmul, map_add, map_add]
        exact add_lt_add hlt_y hlt_z
      exact (ne_of_lt hlt_sum) (congrArg m.toSyn hsum)
    have hfr_msg : f + r ∈ msg S := by
      refine mem_msg.mpr ⟨hfrS, hfr0, fun y hy z hz hsum ↦ ?_⟩
      by_contra! hne
      have hle_y : m.toSyn r ≤ m.toSyn y := multiplicity_le_of_mem hSne hy hne.1
      have hlt_z : m.toSyn f < m.toSyn z := ordinary_mem_of_frobenius_lt hord hF z hz hne.2
      have hlt_sum : m.toSyn (f + r) < m.toSyn (y + z) := by
        rw [map_add, map_add, add_comm (m.toSyn f)]
        exact add_lt_add_of_le_of_lt hle_y hlt_z
      exact (ne_of_lt hlt_sum) (congrArg m.toSyn hsum)
    have h2f_ne_fr : 2 • f ≠ f + r := fun h ↦ by
      rw [two_nsmul] at h
      exact (ne_of_lt hlt_fr) (congrArg m.toSyn (add_left_cancel h))
    have h2f_not_msg' : 2 • f ∉ msg S' := fun h ↦ by
      have hfS' : f ∈ S' := (mem_adjoinSpecialGap hf_sg).mpr (Or.inl rfl)
      rcases (mem_msg.mp h).2.2 f hfS' f hfS' (two_nsmul f) with h0 | h0 <;>
        exact frobenius_ne_zero hF h0
    have hfr_not_msg' : f + r ∉ msg S' := fun h ↦ by
      have hfS' : f ∈ S' := (mem_adjoinSpecialGap hf_sg).mpr (Or.inl rfl)
      have hrS' : r ∈ S' := (mem_adjoinSpecialGap hf_sg).mpr (Or.inr hrS)
      rcases (mem_msg.mp h).2.2 f hfS' r hrS' rfl with h0 | h0
      · exact frobenius_ne_zero hF h0
      · exact hr0 h0
    have hA_sub : msg S' \ {f} ⊆ msg S := by
      rw [hS_eq]
      exact msg_diff_subset_msg_eraseGenerator hf_msg'
    have hmsg'_fin : (msg S').Finite := fg_iff_finite_msg.mp (hS'C.fg IsAffineIntegerCone.fg)
    have hmsg_fin : (msg S).Finite := fg_iff_finite_msg.mp (hS.fg IsAffineIntegerCone.fg)
    have he' : embeddingDim S' = (msg S' \ {f}).ncard + 1 := by
      rw [embeddingDim_def,
        ← Set.ncard_insert_of_notMem (a := f) (s := msg S' \ {f}) (by simp) hmsg'_fin.sdiff]
      congr 1
      ext x
      by_cases hxf : x = f
      · subst hxf; simp [hf_msg']
      · simp [hxf]
    have h_ins_sub : insert (2 • f) (insert (f + r) (msg S' \ {f})) ⊆ msg S := by
      intro x hx
      rcases hx with rfl | rfl | hxA
      · exact h2f_msg
      · exact hfr_msg
      · exact hA_sub hxA
    have h2f_notA : 2 • f ∉ insert (f + r) (msg S' \ {f}) := by
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or]
      exact ⟨h2f_ne_fr, fun h ↦ h2f_not_msg' h.1⟩
    have hfr_notA : f + r ∉ msg S' \ {f} := fun h ↦ hfr_not_msg' h.1
    have hle_e : embeddingDim S' + 1 ≤ embeddingDim S := by
      have hcard_ins :
          (insert (2 • f) (insert (f + r) (msg S' \ {f}))).ncard =
            (msg S' \ {f}).ncard + 2 := by
        rw [Set.ncard_insert_of_notMem h2f_notA (hmsg'_fin.sdiff.insert _),
          Set.ncard_insert_of_notMem hfr_notA hmsg'_fin.sdiff]
      have hle_ncard :
          (insert (2 • f) (insert (f + r) (msg S' \ {f}))).ncard ≤ (msg S).ncard :=
        Set.ncard_le_ncard h_ins_sub hmsg_fin
      rw [hcard_ins] at hle_ncard
      rw [he', embeddingDim_def]
      omega
    omega

/-- Proposition (Section 4): every ordinary `C`-semigroup `S` in a nontrivial affine integer cone
`C ≠ ⊥` satisfies `genus C S < embeddingDim S`. -/
theorem prop_ordinary_genus_lt_embeddingDim {p : ℕ} {C S : AddSubmonoid (Fin p →₀ ℕ)}
    [IsAffineIntegerCone C] (hCne : C ≠ ⊥) (m : MonomialOrder (Fin p))
    (hord : IsOrdinaryConeSemigroup C S m) : genus C S < embeddingDim S :=
  prop_ordinary_genus_lt_embeddingDim_aux (genus C S) hCne m hord rfl

end GenusAndEmbeddingDim

/-! ### Saturated and Arf properties of ordinary `C`-semigroups -/

section SaturatedAndArf

/-- Lemma (`satu-arf`): every saturated `C`-semigroup is an Arf `C`-semigroup. -/
theorem lemma_satu_arf {p : ℕ} {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsSaturatedConeSemigroup C S) : IsArfConeSemigroup C S :=
  hS.isArfConeSemigroup

/-- Proposition: every ordinary `C`-semigroup is saturated relative to `C`. -/
theorem prop_ordinary_saturated {p : ℕ} {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hord : IsOrdinaryConeSemigroup C S m) :
    IsSaturatedConeSemigroup C S := by
  obtain ⟨c, -, rfl⟩ := hord.ordinarySemigroup
  refine (isSaturatedConeSemigroup_def C _).mpr ⟨ordinarySemigroup_le C m c, ?_⟩
  intro r s hs sSeq hsSeq z t htC ht_eq
  by_cases hs0 : s = 0
  · subst hs0
    have hseq0 : ∀ i : Fin r, sSeq i = 0 := fun i ↦
      le_antisymm (coneLe_imp_le (hsSeq i).2) (fun _ ↦ Nat.zero_le _)
    have ht0 : t = 0 := orthantToInt_injective p (by
      rw [ht_eq, map_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hseq0 i, map_zero, smul_zero])
    rw [ht0, add_zero]
    exact mem_ordinarySemigroup.mpr (Or.inl rfl)
  · rcases mem_ordinarySemigroup.mp hs with rfl | ⟨hsC, hcs⟩
    · exact (hs0 rfl).elim
    · refine mem_ordinarySemigroup.mpr (Or.inr ⟨C.add_mem hsC htC, ?_⟩)
      rw [map_add]
      exact le_add_of_le_of_nonneg hcs (m.zero_le _)

/-- Corollary: every ordinary `C`-semigroup is an Arf `C`-semigroup. -/
theorem coro_ordinary_arf {p : ℕ} {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hord : IsOrdinaryConeSemigroup C S m) :
    IsArfConeSemigroup C S :=
  lemma_satu_arf (prop_ordinary_saturated hord)

end SaturatedAndArf

/-! ### Weight bounds on `msg(S_c)`: Erratum on single-ray cones, sharp repair, and lower bound -/

section WeightBounds

/-- Counterexample showing Lemma `upperboundMSG` fails when `C` has only `1` extremal ray:
for `p = 1`, `C = ⊤`, `m = degLex`, `w = fun _ ↦ 1`, `c = Finsupp.single 0 3`, we have
`5 ∈ msg(S_c)` whereas the single ray multiplicity sum has weight `3 < 5`. -/
theorem erratum_upperboundMSG_one_ray :
    let m := MonomialOrder.degLex (σ := Fin 1)
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 →₀ ℕ := Finsupp.single 0 3
    let S := ordinarySemigroup (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)) m c
    (extremalRays (⊤ : AddSubmonoid (Fin 1 →₀ ℕ))).card = 1 ∧
      IsPrimaryWeight m w ∧
      IsConeSemigroup ⊤ S ∧
      Finsupp.single 0 5 ∈ msg S ∧
      primaryWeight w
          (∑ τ ∈ extremalRays (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)), rayMultiplicity ⊤ S τ) = 3 ∧
      primaryWeight w (Finsupp.single 0 5) = 5 ∧
      primaryWeight w
          (∑ τ ∈ extremalRays (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)), rayMultiplicity ⊤ S τ) <
        primaryWeight w (Finsupp.single 0 5) := by
  intro m w c S
  have hw : IsPrimaryWeight m w := isPrimaryWeight_degLex 1
  have hS : IsConeSemigroup ⊤ S :=
    isConeSemigroup_ordinarySemigroup (hasFiniteInitialSegments_degLex ⊤) trivial
  have hle_iff : ∀ a b : ℕ, m.toSyn (Finsupp.single 0 a) ≤ m.toSyn (Finsupp.single 0 b) ↔ a ≤ b :=
    fun a b ↦ by
      refine ⟨fun h ↦ ?_, fun hab ↦ m.toSyn_monotone (Finsupp.single_mono hab)⟩
      have hpw := hw.primaryWeight_le_of_le h
      simpa [w, primaryWeight_def] using hpw
  have hmem_iff : ∀ x : Fin 1 →₀ ℕ, x ∈ S ↔ x 0 = 0 ∨ 3 ≤ x 0 := fun x ↦ by
    have hx : x = Finsupp.single 0 (x 0) :=
      Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [mem_ordinarySemigroup]
    conv_lhs => rw [hx]
    simp only [Finsupp.single_eq_zero, AddSubmonoid.mem_top, true_and, c, hle_iff]
  have hmsg5 : Finsupp.single 0 5 ∈ msg S := by
    refine mem_msg.mpr ⟨(hmem_iff _).mpr (Or.inr (by simp)), by simp, fun y hy z hz hsum ↦ ?_⟩
    by_contra! hne
    have hy0 : y 0 ≠ 0 := fun h ↦ hne.1 (Finsupp.ext fun i ↦ by fin_cases i; exact h)
    have hz0 : z 0 ≠ 0 := fun h ↦ hne.2 (Finsupp.ext fun i ↦ by fin_cases i; exact h)
    have hy3 : 3 ≤ y 0 := ((hmem_iff y).mp hy).resolve_left hy0
    have hz3 : 3 ≤ z 0 := ((hmem_iff z).mp hz).resolve_left hz0
    have h0 : 5 = y 0 + z 0 := by
      simpa using congrArg (fun v : Fin 1 →₀ ℕ ↦ v 0) hsum
    omega
  let τ₀ : AddSubmonoid (Fin 1 →₀ ℕ) := AddSubmonoid.closure {Finsupp.single 0 1}
  have hextr_eq : extremalRays (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)) = {τ₀} := by
    rw [extremalRays_top, Finset.univ_unique, Finset.map_singleton]
    rfl
  have hτ₀ : IsExtremalRay ⊤ τ₀ := isExtremalRay_top_iff.mpr ⟨0, rfl⟩
  have hrgen : rayGen hτ₀ = Finsupp.single 0 1 := by
    have hle : rayGen hτ₀ ≤ Finsupp.single 0 1 :=
      rayGen_le_of_mem hτ₀ (AddSubmonoid.subset_closure rfl) (by simp)
    have hne0 : rayGen hτ₀ ≠ 0 := rayGen_ne_zero hτ₀
    have h0pos : 0 < (rayGen hτ₀) 0 := by
      by_contra hle0
      exact hne0 (Finsupp.ext fun i ↦ by
        fin_cases i
        simpa using Nat.eq_zero_of_not_pos hle0)
    have h0le1 : (rayGen hτ₀) 0 ≤ 1 := by simpa using hle 0
    have h0eq1 : (rayGen hτ₀) 0 = 1 := by omega
    exact Finsupp.ext fun i ↦ by fin_cases i; simpa using h0eq1
  have hmult : rayMultiplicity ⊤ S τ₀ = c := by
    refine (rayMultiplicity_eq_iff hτ₀ hS).mpr ⟨?_, ?_, ?_, fun y hyτ hyS hy0 ↦ ?_⟩
    · rw [mem_ray_iff_exists_nsmul hτ₀, hrgen]
      exact ⟨3, by simp [c]⟩
    · exact (hmem_iff c).mpr (Or.inr (by simp [c]))
    · simp [c]
    · have hy0' : y 0 ≠ 0 := fun h ↦ hy0 (Finsupp.ext fun i ↦ by fin_cases i; exact h)
      have hy3 : 3 ≤ y 0 := ((hmem_iff y).mp hyS).resolve_left hy0'
      intro i; fin_cases i; simpa [c] using hy3
  have hsum_eq :
      primaryWeight w
          (∑ τ ∈ extremalRays (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)), rayMultiplicity ⊤ S τ) = 3 := by
    rw [hextr_eq, Finset.sum_singleton, hmult]
    simp [w, c, primaryWeight_def]
  have h5_eq : primaryWeight w (Finsupp.single 0 5) = 5 := by
    simp [w, primaryWeight_def]
  refine ⟨card_extremalRays_top 1, hw, hS, hmsg5, hsum_eq, h5_eq, ?_⟩
  rw [hsum_eq, h5_eq]
  norm_num

private lemma primaryWeight_sum {p : ℕ} {ι : Type*} (w : Fin p → ℝ) (s : Finset ι)
    (f : ι → Fin p →₀ ℕ) :
    primaryWeight w (∑ i ∈ s, f i) = ∑ i ∈ s, primaryWeight w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, primaryWeight_add, ih, Finset.sum_insert ha]

/-- Sharp repair of Lemma `upperboundMSG`: when `C` is an affine integer cone with at least `2`
extremal rays and `w` is a primary weight for `m`, every minimal generator `x ∈ msg(S_c)` satisfies
`primaryWeight w x ≤ primaryWeight w (∑ τ ∈ extremalRays C, rayMultiplicity C S_c τ)`. -/
theorem lemma_upperboundMSG {p : ℕ} {C : AddSubmonoid (Fin p →₀ ℕ)} [IsAffineIntegerCone C]
    (h2 : 2 ≤ (extremalRays C).card) {m : MonomialOrder (Fin p)} {w : Fin p → ℝ}
    (hw : IsPrimaryWeight m w) {c : Fin p →₀ ℕ}
    (hS : IsConeSemigroup C (ordinarySemigroup C m c))
    {x : Fin p →₀ ℕ} (hx : x ∈ msg (ordinarySemigroup C m c)) :
    primaryWeight w x ≤
      primaryWeight w (∑ τ ∈ extremalRays C, rayMultiplicity C (ordinarySemigroup C m c) τ) := by
  classical
  set S := ordinarySemigroup C m c
  by_contra! hgt
  by_cases hcase1 : ∃ τ ∈ extremalRays C, coneLe C (rayMultiplicity C S τ) x
  · obtain ⟨τ, hτmem, ⟨h, hhC, hxh⟩⟩ := hcase1
    have hτ := mem_extremalRays.mp hτmem
    have hm_S : rayMultiplicity C S τ ∈ S := rayMultiplicity_mem_semigroup hτ hS
    have hm_ne0 : rayMultiplicity C S τ ≠ 0 := rayMultiplicity_ne_zero hτ hS
    have herase_ne : ((extremalRays C).erase τ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hτmem]
      omega
    obtain ⟨τ', hτ'mem⟩ := herase_ne
    have hτ'mem_ext : τ' ∈ extremalRays C := Finset.mem_of_mem_erase hτ'mem
    have hτ' := mem_extremalRays.mp hτ'mem_ext
    have hm'_S : rayMultiplicity C S τ' ∈ S := rayMultiplicity_mem_semigroup hτ' hS
    have hm'_ne0 : rayMultiplicity C S τ' ≠ 0 := rayMultiplicity_ne_zero hτ' hS
    have hsum_split :
        primaryWeight w (∑ u ∈ extremalRays C, rayMultiplicity C S u) =
          primaryWeight w (rayMultiplicity C S τ) +
            ∑ u ∈ (extremalRays C).erase τ, primaryWeight w (rayMultiplicity C S u) := by
      rw [primaryWeight_sum, ← Finset.add_sum_erase _ _ hτmem]
    have hwx_split :
        primaryWeight w x = primaryWeight w (rayMultiplicity C S τ) + primaryWeight w h := by
      rw [← hxh, primaryWeight_add]
    have hwh_gt :
        ∑ u ∈ (extremalRays C).erase τ, primaryWeight w (rayMultiplicity C S u) <
          primaryWeight w h := by
      linarith
    have hnonneg_term : ∀ u, 0 ≤ primaryWeight w (rayMultiplicity C S u) := fun u ↦ by
      rw [← primaryWeight_zero w]
      exact primaryWeight_le_of_le (fun i ↦ (hw.pos i).le) fun _ ↦ Nat.zero_le _
    have hm'_le_sum :
        primaryWeight w (rayMultiplicity C S τ') ≤
          ∑ u ∈ (extremalRays C).erase τ, primaryWeight w (rayMultiplicity C S u) :=
      Finset.single_le_sum (fun u _ ↦ hnonneg_term u) hτ'mem
    have hcm' : m.toSyn c ≤ m.toSyn (rayMultiplicity C S τ') := by
      rcases mem_ordinarySemigroup.mp hm'_S with h0 | ⟨-, hle⟩
      · exact (hm'_ne0 h0).elim
      · exact hle
    have hwc_le : primaryWeight w c ≤ primaryWeight w (rayMultiplicity C S τ') :=
      hw.primaryWeight_le_of_le hcm'
    have hwc_lt : primaryWeight w c < primaryWeight w h :=
      lt_of_le_of_lt (le_trans hwc_le hm'_le_sum) hwh_gt
    have hch_lt : m.toSyn c < m.toSyn h := hw.lt_of_primaryWeight_lt hwc_lt
    have hwh_pos : 0 < primaryWeight w h := by
      have hwc_nonneg : 0 ≤ primaryWeight w c := by
        rw [← primaryWeight_zero w]
        exact primaryWeight_le_of_le (fun i ↦ (hw.pos i).le) fun _ ↦ Nat.zero_le _
      linarith
    have hh0 : h ≠ 0 := fun h0 ↦ by
      rw [h0, primaryWeight_zero] at hwh_pos
      exact lt_irrefl 0 hwh_pos
    have hhS : h ∈ S := mem_ordinarySemigroup.mpr (Or.inr ⟨hhC, hch_lt.le⟩)
    rcases (mem_msg.mp hx).2.2 (rayMultiplicity C S τ) hm_S h hhS hxh.symm with h0 | h0
    · exact hm_ne0 h0
    · exact hh0 h0
  · push Not at hcase1
    have hxC : x ∈ C := ordinarySemigroup_le C m c (mem_msg.mp hx).1
    obtain ⟨q, hq_nonneg, hq_sum⟩ := exists_nonneg_rat_sum_rayGen hxC
    have hex :
        ∀ τ : {τ // τ ∈ extremalRays C},
          ∃ k : ℕ, 0 < k ∧ rayMultiplicity C S τ.1 = k • rayGen (mem_extremalRays.mp τ.2) :=
      fun τ ↦ rayMultiplicity_exists_pos_nsmul (mem_extremalRays.mp τ.2) hS
    let k : {τ // τ ∈ extremalRays C} → ℕ := fun τ ↦ (hex τ).choose
    have hk_pos : ∀ τ, 0 < k τ := fun τ ↦ (hex τ).choose_spec.1
    have hk_eq : ∀ τ, rayMultiplicity C S τ.1 = k τ • rayGen (mem_extremalRays.mp τ.2) :=
      fun τ ↦ (hex τ).choose_spec.2
    let lam : {τ // τ ∈ extremalRays C} → ℚ := fun τ ↦ q τ / (k τ : ℚ)
    have hlam_nonneg : ∀ τ, 0 ≤ lam τ := fun τ ↦ div_nonneg (hq_nonneg τ) (Nat.cast_nonneg _)
    have hx_rat :
        orthantToRat p x =
          ∑ τ : {τ // τ ∈ extremalRays C}, lam τ • orthantToRat p (rayMultiplicity C S τ.1) := by
      rw [hq_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hk_eq τ, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hk_pos τ).ne')]
    have hlam_lt : ∀ τ, lam τ < 1 := by
      by_contra! hge
      obtain ⟨τ₀, hτ₀⟩ := hge
      set m₀ : Fin p →₀ ℕ := rayMultiplicity C S τ₀.1
      have hm₀_le : m₀ ≤ x := Finsupp.le_def.mpr fun i ↦ by
        have hxi := congrFun hx_rat i
        rw [Finset.sum_apply] at hxi
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₀)] at hxi
        have hrest_nonneg :
            0 ≤ ∑ τ ∈ Finset.univ.erase τ₀,
              (lam τ • orthantToRat p (rayMultiplicity C S τ.1)) i :=
          Finset.sum_nonneg fun τ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, orthantToRat_apply]
            exact mul_nonneg (hlam_nonneg τ) (Nat.cast_nonneg _)
        have hm₀i_le : (m₀ i : ℚ) ≤ lam τ₀ * (m₀ i : ℚ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) hτ₀
        have hxi' : (x i : ℚ) = lam τ₀ * (m₀ i : ℚ) +
            ∑ τ ∈ Finset.univ.erase τ₀,
              (lam τ • orthantToRat p (rayMultiplicity C S τ.1)) i := by
          simpa [m₀, orthantToRat_apply] using hxi
        exact (Nat.cast_le (α := ℚ)).mp <| calc
          (m₀ i : ℚ) ≤ lam τ₀ * (m₀ i : ℚ) := hm₀i_le
          _ ≤ lam τ₀ * (m₀ i : ℚ) +
              ∑ τ ∈ Finset.univ.erase τ₀,
                (lam τ • orthantToRat p (rayMultiplicity C S τ.1)) i :=
            le_add_of_nonneg_right hrest_nonneg
          _ = (x i : ℚ) := hxi'.symm
      let z : Fin p →₀ ℕ := x - m₀
      have hm₀z : m₀ + z = x := Finsupp.ext fun i ↦ Nat.add_sub_of_le (hm₀_le i)
      obtain ⟨A, -, -, hK⟩ := IsAffineIntegerCone.exists_rat_hull_latticePoints C
      set K : PointedCone ℚ (Fin p → ℚ) :=
        PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))
      have hm_memK : ∀ τ : {τ // τ ∈ extremalRays C},
          orthantToRat p (rayMultiplicity C S τ.1) ∈ K := fun τ ↦ by
        rw [← PointedCone.mem_latticePoints, hK]
        exact ordinarySemigroup_le C m c
          (rayMultiplicity_mem_semigroup (mem_extremalRays.mp τ.2) hS)
      have hz_rat :
          orthantToRat p z =
            (lam τ₀ - 1) • orthantToRat p m₀ +
              ∑ τ ∈ Finset.univ.erase τ₀, lam τ • orthantToRat p (rayMultiplicity C S τ.1) := by
        have hadd : orthantToRat p m₀ + orthantToRat p z = orthantToRat p x := by
          rw [← map_add, hm₀z]
        rw [hx_rat, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₀)] at hadd
        have hsplit :
            lam τ₀ • orthantToRat p m₀ =
              orthantToRat p m₀ + (lam τ₀ - 1) • orthantToRat p m₀ := by
          calc
            lam τ₀ • orthantToRat p m₀ = (1 + (lam τ₀ - 1)) • orthantToRat p m₀ := by ring_nf
            _ = orthantToRat p m₀ + (lam τ₀ - 1) • orthantToRat p m₀ := by
              rw [add_smul, one_smul]
        change orthantToRat p m₀ + orthantToRat p z =
          lam τ₀ • orthantToRat p m₀ +
            ∑ τ ∈ Finset.univ.erase τ₀, lam τ • orthantToRat p (rayMultiplicity C S τ.1) at hadd
        rw [hsplit, add_assoc] at hadd
        exact add_left_cancel hadd
      have hzK : orthantToRat p z ∈ K := by
        rw [hz_rat]
        refine add_mem (K.smul_mem (sub_nonneg.mpr hτ₀) (hm_memK τ₀)) ?_
        refine Finset.sum_induction _ (fun v ↦ v ∈ K) (fun _ _ ha hb ↦ add_mem ha hb)
          K.zero_mem fun τ _ ↦ K.smul_mem (hlam_nonneg τ) (hm_memK τ)
      have hzC : z ∈ C := by
        rw [← hK, PointedCone.mem_latticePoints]
        exact hzK
      exact hcase1 τ₀.1 τ₀.2 ⟨z, hzC, hm₀z⟩
    have hwx_eq :
        primaryWeight w x =
          ∑ τ : {τ // τ ∈ extremalRays C},
            (lam τ : ℝ) * primaryWeight w (rayMultiplicity C S τ.1) := by
      have hx_real : ∀ i : Fin p,
          (x i : ℝ) =
            ∑ τ : {τ // τ ∈ extremalRays C},
              (lam τ : ℝ) * (rayMultiplicity C S τ.1 i : ℝ) := fun i ↦ by
        have hxi := congrFun hx_rat i
        rw [Finset.sum_apply] at hxi
        have hxiR := congrArg ((↑) : ℚ → ℝ) hxi
        simpa [orthantToRat_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using hxiR
      calc
        primaryWeight w x = ∑ i : Fin p, w i * (x i : ℝ) := primaryWeight_def w x
        _ = ∑ i : Fin p, w i *
              ∑ τ : {τ // τ ∈ extremalRays C},
                (lam τ : ℝ) * (rayMultiplicity C S τ.1 i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hx_real i]
        _ = ∑ i : Fin p, ∑ τ : {τ // τ ∈ extremalRays C},
              (lam τ : ℝ) * (w i * (rayMultiplicity C S τ.1 i : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
        _ = ∑ τ : {τ // τ ∈ extremalRays C},
              (lam τ : ℝ) * primaryWeight w (rayMultiplicity C S τ.1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [← Finset.mul_sum, primaryWeight_def]
    have hwx_le :
        primaryWeight w x ≤
          primaryWeight w (∑ τ ∈ extremalRays C, rayMultiplicity C S τ) := by
      rw [hwx_eq, primaryWeight_sum]
      calc
        ∑ τ : {τ // τ ∈ extremalRays C},
            (lam τ : ℝ) * primaryWeight w (rayMultiplicity C S τ.1)
            ≤ ∑ τ : {τ // τ ∈ extremalRays C}, primaryWeight w (rayMultiplicity C S τ.1) := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          have hpw_nonneg : 0 ≤ primaryWeight w (rayMultiplicity C S τ.1) := by
            rw [← primaryWeight_zero w]
            exact primaryWeight_le_of_le (fun i ↦ (hw.pos i).le) fun _ ↦ Nat.zero_le _
          have hlam_le : (lam τ : ℝ) ≤ 1 := by exact_mod_cast (hlam_lt τ).le
          exact mul_le_of_le_one_left hpw_nonneg hlam_le
        _ = ∑ τ ∈ extremalRays C, primaryWeight w (rayMultiplicity C S τ) :=
          Finset.sum_coe_sort (extremalRays C) fun τ ↦ primaryWeight w (rayMultiplicity C S τ)
    linarith

/-- Lemma (`lowerboundMSG`): any nonzero element `x ∈ S_c` with primary weight strictly less than
`2 * primaryWeight w c` belongs to `msg(S_c)`. -/
theorem lemma_lowerboundMSG {p : ℕ} {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {w : Fin p → ℝ} (hw : IsPrimaryWeight m w) {c : Fin p →₀ ℕ}
    {x : Fin p →₀ ℕ} (hxS : x ∈ ordinarySemigroup C m c) (hx0 : x ≠ 0)
    (hlt : primaryWeight w x < 2 * primaryWeight w c) :
    x ∈ msg (ordinarySemigroup C m c) := by
  refine mem_msg.mpr ⟨hxS, hx0, fun y hy z hz hsum ↦ ?_⟩
  by_contra! hne
  have hy_ge : m.toSyn c ≤ m.toSyn y := by
    rcases mem_ordinarySemigroup.mp hy with h0 | ⟨-, hle⟩
    · exact (hne.1 h0).elim
    · exact hle
  have hz_ge : m.toSyn c ≤ m.toSyn z := by
    rcases mem_ordinarySemigroup.mp hz with h0 | ⟨-, hle⟩
    · exact (hne.2 h0).elim
    · exact hle
  have hwy := hw.primaryWeight_le_of_le hy_ge
  have hwz := hw.primaryWeight_le_of_le hz_ge
  have hwx : primaryWeight w x = primaryWeight w y + primaryWeight w z := by
    rw [hsum, primaryWeight_add]
  linarith

end WeightBounds

/-! ### Minimal generating set and embedding dimension for ordinary `ℕ²`-semigroups (`degLex`) -/

section TwoDimDegLexMsg

private lemma degree_eq_add_two {x : Fin 2 →₀ ℕ} : x.degree = x 0 + x 1 := by
  conv_lhs => rw [eq_vec2 x, degree_vec2]

private lemma mem_ordinary_top_degLex_vec2_iff {c₁ c₂ : ℕ} {x : Fin 2 →₀ ℕ} :
    x ∈ ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂) ↔
      x = 0 ∨ c₁ + c₂ < x.degree ∨ (x.degree = c₁ + c₂ ∧ c₁ ≤ x 0) := by
  rw [mem_ordinarySemigroup]
  refine or_congr_right ?_
  simp only [AddSubmonoid.mem_top, true_and]
  conv_lhs => rw [eq_vec2 x]
  rw [degLex_vec2_le_iff, degree_eq_add_two]
  omega

private lemma degLex_lt_vec2_zero_iff (d : ℕ) {x : Fin 2 →₀ ℕ} :
    (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 d) ↔
      x.degree < d := by
  conv_lhs => rw [eq_vec2 x]
  rw [degLex_vec2_lt_iff, degree_eq_add_two]
  omega

private lemma ncard_degree_lt (d : ℕ) :
    ({x : Fin 2 →₀ ℕ | x.degree < d}).ncard = d * (d + 1) / 2 := by
  have heq :
      {x : Fin 2 →₀ ℕ | x.degree < d} =
        {x : Fin 2 →₀ ℕ |
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 d)} := by
    ext x; exact (degLex_lt_vec2_zero_iff d).symm
  rw [heq, ncard_lt_top_degLex_vec2 0 d, zero_add, add_zero]

private lemma ncard_degree_interval (a b : ℕ) (hab : a ≤ b) :
    ({x : Fin 2 →₀ ℕ | a ≤ x.degree ∧ x.degree < b}).ncard =
      b * (b + 1) / 2 - a * (a + 1) / 2 := by
  have hsub : {x : Fin 2 →₀ ℕ | x.degree < a} ⊆ {x : Fin 2 →₀ ℕ | x.degree < b} :=
    fun _ hx ↦ lt_of_lt_of_le hx hab
  have hsdiff :
      {x : Fin 2 →₀ ℕ | x.degree < b} \ {x : Fin 2 →₀ ℕ | x.degree < a} =
        {x : Fin 2 →₀ ℕ | a ≤ x.degree ∧ x.degree < b} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  have hfin : ({x : Fin 2 →₀ ℕ | x.degree < b}).Finite :=
    (Finsupp.finite_of_degree_le (σ := Fin 2) b).subset fun _ h ↦
      show _ ≤ b from (Set.mem_ofPred_eq.mp h).le
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  rw [hsdiff, ncard_degree_lt b, ncard_degree_lt a] at hsplit
  omega

private lemma ncard_degree_eq_and_lt (d a : ℕ) (ha : a ≤ d + 1) :
    ({x : Fin 2 →₀ ℕ | x.degree = d ∧ x 0 < a}).ncard = a := by
  let f : ℕ → Fin 2 →₀ ℕ := fun k ↦ vec2 k (d - k)
  have himg : f '' (Finset.range a : Set ℕ) = {x : Fin 2 →₀ ℕ | x.degree = d ∧ x 0 < a} := by
    ext x
    simp only [f, Set.mem_image, Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simp only [degree_vec2, vec2_apply_zero]
      exact ⟨by omega, hk⟩
    · rintro ⟨hdeg, hx0⟩
      refine ⟨x 0, hx0, ?_⟩
      rw [degree_eq_add_two] at hdeg
      conv_rhs => rw [eq_vec2 x]
      rw [vec2_inj]
      exact ⟨rfl, by omega⟩
  have hinj : Function.Injective f := fun k₁ k₂ h ↦ by
    simpa [f] using (vec2_inj.mp h).1
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_degree_eq_and_ge (d a : ℕ) (ha : a ≤ d) :
    ({x : Fin 2 →₀ ℕ | x.degree = d ∧ a ≤ x 0}).ncard = d - a + 1 := by
  let f : ℕ → Fin 2 →₀ ℕ := fun k ↦ vec2 (a + k) (d - a - k)
  have himg :
      f '' (Finset.range (d - a + 1) : Set ℕ) = {x : Fin 2 →₀ ℕ | x.degree = d ∧ a ≤ x 0} := by
    ext x
    simp only [f, Set.mem_image, Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simp only [degree_vec2, vec2_apply_zero]
      exact ⟨by omega, by omega⟩
    · rintro ⟨hdeg, hax0⟩
      refine ⟨x 0 - a, ?_, ?_⟩
      · rw [degree_eq_add_two] at hdeg; omega
      · rw [degree_eq_add_two] at hdeg
        conv_rhs => rw [eq_vec2 x]
        rw [vec2_inj]
        exact ⟨by omega, by omega⟩
  have hinj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h0 := (vec2_inj.mp h).1
    omega
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

/-- Proposition (`propOR0`, minimal generators): for `c = (0, c₂)` with `c₂ ≠ 0`, the minimal
generating set of `ordinarySemigroup ⊤ degLex (vec2 0 c₂)` is `{x | c₂ ≤ x.degree ≤ 2 * c₂ - 1}`. -/
theorem prop_propOR0_msg (c₂ : ℕ) (hc₂ : c₂ ≠ 0) :
    msg (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 0 c₂)) =
      {x : Fin 2 →₀ ℕ | c₂ ≤ x.degree ∧ x.degree ≤ 2 * c₂ - 1} := by
  let m := MonomialOrder.degLex (σ := Fin 2)
  let S := ordinarySemigroup ⊤ m (vec2 0 c₂)
  have hc0 : vec2 0 c₂ ≠ 0 := by simp [hc₂]
  have hmemS : ∀ z : Fin 2 →₀ ℕ, z ∈ S ↔ z = 0 ∨ c₂ ≤ z.degree := fun z ↦ by
    rw [mem_ordinary_top_degLex_vec2_iff]
    refine or_congr_right ?_
    omega
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hxS, hx0, hdecomp⟩ := mem_msg.mp hx
    have hc₂_le : c₂ ≤ x.degree := ((hmemS x).mp hxS).resolve_left hx0
    refine ⟨hc₂_le, ?_⟩
    by_contra! hgt
    have h2le : 2 * c₂ ≤ x.degree := by omega
    rw [degree_eq_add_two] at h2le
    rcases le_or_gt c₂ (x 0) with hx0_ge | hx0_lt
    · let y := vec2 c₂ 0
      let z := vec2 (x 0 - c₂) (x 1)
      have hyz : x = y + z := by
        rw [eq_vec2 x, vec2_add, vec2_inj]
        exact ⟨by omega, by omega⟩
      have hyS : y ∈ S := (hmemS y).mpr (Or.inr (by simp [y]))
      have hzS : z ∈ S := (hmemS z).mpr (Or.inr (by simp [z]; omega))
      rcases hdecomp y hyS z hzS hyz with hy0 | hz0
      · exact hc₂ (by simpa [y] using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hy0)
      · have hzdeg : z.degree = 0 := by rw [hz0, map_zero]
        simp only [z, degree_vec2] at hzdeg
        omega
    · have hx1_ge : c₂ ≤ x 1 := by omega
      let y := vec2 0 c₂
      let z := vec2 (x 0) (x 1 - c₂)
      have hyz : x = y + z := by
        rw [eq_vec2 x, vec2_add, vec2_inj]
        exact ⟨by omega, by omega⟩
      have hyS : y ∈ S := (hmemS y).mpr (Or.inr (by simp [y]))
      have hzS : z ∈ S := (hmemS z).mpr (Or.inr (by simp [z]; omega))
      rcases hdecomp y hyS z hzS hyz with hy0 | hz0
      · exact hc0 hy0
      · have hzdeg : z.degree = 0 := by rw [hz0, map_zero]
        simp only [z, degree_vec2] at hzdeg
        omega
  · rintro ⟨hc₂_le, hle_top⟩
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hc₂_le
      omega
    have hxS : x ∈ S := (hmemS x).mpr (Or.inr hc₂_le)
    refine lemma_lowerboundMSG (isPrimaryWeight_degLex 2) (c := vec2 0 c₂) hxS hx0 ?_
    rw [primaryWeight_eq_degree_of_ones, primaryWeight_eq_degree_of_ones, degree_vec2, zero_add]
    exact_mod_cast (by omega : x.degree < 2 * c₂)

/-- Proposition (`propOR0`, embedding dimension): for `c = (0, c₂)` with `c₂ ≠ 0`,
`embeddingDim (ordinarySemigroup ⊤ degLex (vec2 0 c₂)) = c₂ * (3 * c₂ + 1) / 2`. -/
theorem prop_propOR0_embeddingDim (c₂ : ℕ) (hc₂ : c₂ ≠ 0) :
    embeddingDim (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 0 c₂)) =
      c₂ * (3 * c₂ + 1) / 2 := by
  rw [embeddingDim_def, prop_propOR0_msg c₂ hc₂]
  have heq :
      {x : Fin 2 →₀ ℕ | c₂ ≤ x.degree ∧ x.degree ≤ 2 * c₂ - 1} =
        {x : Fin 2 →₀ ℕ | c₂ ≤ x.degree ∧ x.degree < 2 * c₂} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    omega
  rw [heq, ncard_degree_interval c₂ (2 * c₂) (by omega)]
  have h1 : (2 * c₂) * (2 * c₂ + 1) / 2 = c₂ * (2 * c₂ + 1) := by
    have hmul : (2 * c₂) * (2 * c₂ + 1) = (c₂ * (2 * c₂ + 1)) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ (by decide)]
  rcases Nat.even_or_odd c₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : (k + k) * (k + k + 1) / 2 = k * (k + k + 1) := by
      have hmul : (k + k) * (k + k + 1) = (k * (k + k + 1)) * 2 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by decide)]
    have h3 : (k + k) * (3 * (k + k) + 1) / 2 = k * (3 * (k + k) + 1) := by
      have hmul : (k + k) * (3 * (k + k) + 1) = (k * (3 * (k + k) + 1)) * 2 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by decide)]
    rw [h1, h2, h3]
    have hle : k * (k + k + 1) ≤ (k + k) * (2 * (k + k) + 1) := by nlinarith
    zify [hle]
    ring
  · have h2 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
      have hmul : (2 * k + 1) * (2 * k + 1 + 1) = ((2 * k + 1) * (k + 1)) * 2 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by decide)]
    have h3 : (2 * k + 1) * (3 * (2 * k + 1) + 1) / 2 = (2 * k + 1) * (3 * k + 2) := by
      have hmul : (2 * k + 1) * (3 * (2 * k + 1) + 1) = ((2 * k + 1) * (3 * k + 2)) * 2 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by decide)]
    rw [h1, h2, h3]
    have hle : (2 * k + 1) * (k + 1) ≤ (2 * k + 1) * (2 * (2 * k + 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    zify [hle]
    ring

/-- The two `degLex`-intervals appearing in Proposition `propOr2` are disjoint. -/
theorem prop_propOr2_intervals_disjoint (c₁ c₂ : ℕ) :
    Disjoint
      {x : Fin 2 →₀ ℕ |
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂) ≤
            (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn (2 • vec2 c₁ c₂)}
      {x : Fin 2 →₀ ℕ |
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 (2 * (c₁ + c₂) + 1)) ≤
            (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂ + vec2 0 (c₁ + c₂ + 1))} := by
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx1 hx2
  have hx_lt : x.degree < 2 * (c₁ + c₂) + 1 := by
    have h1 := hx1.2
    rw [nsmul_vec2] at h1
    conv_lhs at h1 => rw [eq_vec2 x]
    rw [degLex_vec2_lt_iff] at h1
    rw [degree_eq_add_two]
    omega
  have hx_ge : 2 * (c₁ + c₂) + 1 ≤ x.degree := by
    have h2 := hx2.1
    conv_rhs at h2 => rw [eq_vec2 x]
    rw [degLex_vec2_le_iff] at h2
    rw [degree_eq_add_two]
    omega
  omega

private lemma mem_propOr2_interval1_iff (c₁ c₂ : ℕ) (hc₁ : c₁ ≠ 0) {x : Fin 2 →₀ ℕ} :
    ((MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂) ≤
        (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
      (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (2 • vec2 c₁ c₂)) ↔
      ((x.degree = c₁ + c₂ ∧ c₁ ≤ x 0) ∨
        (c₁ + c₂ + 1 ≤ x.degree ∧ x.degree ≤ 2 * (c₁ + c₂) - 1) ∨
        (x.degree = 2 * (c₁ + c₂) ∧ x 0 < 2 * c₁)) := by
  rw [nsmul_vec2]
  conv_lhs => rw [eq_vec2 x]
  rw [degLex_vec2_le_iff, degLex_vec2_lt_iff, degree_eq_add_two]
  omega

private lemma mem_propOr2_interval2_iff (c₁ c₂ : ℕ) {x : Fin 2 →₀ ℕ} :
    ((MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 (2 * (c₁ + c₂) + 1)) ≤
        (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
      (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂ + vec2 0 (c₁ + c₂ + 1))) ↔
      (x.degree = 2 * (c₁ + c₂) + 1 ∧ x 0 < c₁) := by
  rw [vec2_add]
  conv_lhs => rw [eq_vec2 x]
  rw [degLex_vec2_le_iff, degLex_vec2_lt_iff, degree_eq_add_two]
  omega

/-- Four-part degree decomposition (equations (625)–(628)) of `msg(S_c)` for `c = (c₁, c₂)` with
`c₁ ≠ 0` under `degLex`. -/
theorem prop_propOr2_msg_eq_four_parts (c₁ c₂ : ℕ) (hc₁ : c₁ ≠ 0) :
    msg (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂)) =
      {x : Fin 2 →₀ ℕ | x.degree = c₁ + c₂ ∧ c₁ ≤ x 0} ∪
      {x : Fin 2 →₀ ℕ | c₁ + c₂ + 1 ≤ x.degree ∧ x.degree ≤ 2 * (c₁ + c₂) - 1} ∪
      {x : Fin 2 →₀ ℕ | x.degree = 2 * (c₁ + c₂) ∧ x 0 < 2 * c₁} ∪
      {x : Fin 2 →₀ ℕ | x.degree = 2 * (c₁ + c₂) + 1 ∧ x 0 < c₁} := by
  let m := MonomialOrder.degLex (σ := Fin 2)
  let d : ℕ := c₁ + c₂
  let S := ordinarySemigroup ⊤ m (vec2 c₁ c₂)
  have hc0 : vec2 c₁ c₂ ≠ 0 := by simp [hc₁]
  have hd_pos : 0 < d := by omega
  have hmemS : ∀ z : Fin 2 →₀ ℕ,
      z ∈ S ↔ z = 0 ∨ d < z.degree ∨ (z.degree = d ∧ c₁ ≤ z 0) :=
    fun z ↦ mem_ordinary_top_degLex_vec2_iff
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hxS, hx0, hdecomp⟩ := mem_msg.mp hx
    have hx_case := ((hmemS x).mp hxS).resolve_left hx0
    have hdeg_le : x.degree ≤ 2 * d + 1 := by
      by_contra! hgt
      have hx_ge : 2 * d + 2 ≤ x.degree := hgt
      let y := vec2 (min (x 0) (d + 1)) (d + 1 - min (x 0) (d + 1))
      let z := x - y
      have hy_le : y ≤ x := by
        rw [eq_vec2 x, vec2_le_vec2]
        rw [degree_eq_add_two] at hx_ge
        exact ⟨min_le_left _ _, by omega⟩
      have hyz : x = y + z := Finsupp.ext fun i ↦ (Nat.add_sub_of_le (hy_le i)).symm
      have hy_deg : y.degree = d + 1 := by simp [y]
      have hz_deg : z.degree = x.degree - (d + 1) := by
        have hsum := congrArg Finsupp.degree hyz
        rw [map_add, hy_deg] at hsum
        omega
      have hyS : y ∈ S := (hmemS y).mpr (Or.inr (Or.inl (by omega)))
      have hzS : z ∈ S := (hmemS z).mpr (Or.inr (Or.inl (by omega)))
      rcases hdecomp y hyS z hzS hyz with hy0 | hz0
      · have hy0' : y.degree = 0 := by rw [hy0, map_zero]
        omega
      · have hz0' : z.degree = 0 := by rw [hz0, map_zero]
        omega
    by_cases hdeg_lt : x.degree < 2 * d
    · rcases hx_case with hgt | ⟨hdeg, hx0_ge⟩
      · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hdeg, hx0_ge⟩))
    · by_cases hdeg_eq : x.degree = 2 * d
      · by_cases hx0_lt : x 0 < 2 * c₁
        · exact Or.inl (Or.inr ⟨hdeg_eq, hx0_lt⟩)
        · exfalso
          have hx0_ge : 2 * c₁ ≤ x 0 := by omega
          rcases le_or_gt c₂ (x 1) with hx1_ge | hx1_lt
          · let y := vec2 c₁ c₂
            let z := vec2 (x 0 - c₁) (x 1 - c₂)
            have hyz : x = y + z := by
              rw [eq_vec2 x, vec2_add, vec2_inj]; exact ⟨by omega, by omega⟩
            have hyS : y ∈ S := (hmemS y).mpr (Or.inr (Or.inr ⟨by simp [y, d], by simp [y]⟩))
            have hzS : z ∈ S := (hmemS z).mpr (Or.inr (Or.inr ⟨by
              simp only [z, degree_vec2]; rw [degree_eq_add_two] at hdeg_eq; omega,
              by simp [z]; omega⟩))
            rcases hdecomp y hyS z hzS hyz with hy0 | hz0
            · exact hc0 hy0
            · have hz0' : z.degree = 0 := by rw [hz0, map_zero]
              simp only [z, degree_vec2] at hz0'
              rw [degree_eq_add_two] at hdeg_eq
              omega
          · have hx0_gt : d + c₁ < x 0 := by
              rw [degree_eq_add_two] at hdeg_eq; omega
            let y := vec2 d 0
            let z := vec2 (x 0 - d) (x 1)
            have hyz : x = y + z := by
              rw [eq_vec2 x, vec2_add, vec2_inj]; exact ⟨by omega, by omega⟩
            have hyS : y ∈ S := (hmemS y).mpr (Or.inr (Or.inr ⟨by simp [y], by simp [y, d]⟩))
            have hzS : z ∈ S := (hmemS z).mpr (Or.inr (Or.inr ⟨by
              simp only [z, degree_vec2]; rw [degree_eq_add_two] at hdeg_eq; omega,
              by simp [z]; omega⟩))
            rcases hdecomp y hyS z hzS hyz with hy0 | hz0
            · simp only [y, vec2_eq_zero_iff] at hy0; omega
            · have hz0' : z.degree = 0 := by rw [hz0, map_zero]
              simp only [z, degree_vec2] at hz0'
              rw [degree_eq_add_two] at hdeg_eq
              omega
      · have hdeg_eq1 : x.degree = 2 * d + 1 := by omega
        by_cases hx0_lt : x 0 < c₁
        · exact Or.inr ⟨hdeg_eq1, hx0_lt⟩
        · exfalso
          have hx0_ge : c₁ ≤ x 0 := by omega
          rcases le_or_gt c₂ (x 1) with hx1_ge | hx1_lt
          · let y := vec2 c₁ c₂
            let z := vec2 (x 0 - c₁) (x 1 - c₂)
            have hyz : x = y + z := by
              rw [eq_vec2 x, vec2_add, vec2_inj]; exact ⟨by omega, by omega⟩
            have hyS : y ∈ S := (hmemS y).mpr (Or.inr (Or.inr ⟨by simp [y, d], by simp [y]⟩))
            have hzS : z ∈ S := (hmemS z).mpr (Or.inr (Or.inl (by
              simp only [z, degree_vec2]; rw [degree_eq_add_two] at hdeg_eq1; omega)))
            rcases hdecomp y hyS z hzS hyz with hy0 | hz0
            · exact hc0 hy0
            · have hz0' : z.degree = 0 := by rw [hz0, map_zero]
              simp only [z, degree_vec2] at hz0'
              rw [degree_eq_add_two] at hdeg_eq1
              omega
          · have hx0_gt : d + c₁ < x 0 := by
              rw [degree_eq_add_two] at hdeg_eq1; omega
            let y := vec2 d 0
            let z := vec2 (x 0 - d) (x 1)
            have hyz : x = y + z := by
              rw [eq_vec2 x, vec2_add, vec2_inj]; exact ⟨by omega, by omega⟩
            have hyS : y ∈ S := (hmemS y).mpr (Or.inr (Or.inr ⟨by simp [y], by simp [y, d]⟩))
            have hzS : z ∈ S := (hmemS z).mpr (Or.inr (Or.inl (by
              simp only [z, degree_vec2]; rw [degree_eq_add_two] at hdeg_eq1; omega)))
            rcases hdecomp y hyS z hzS hyz with hy0 | hz0
            · simp only [y, vec2_eq_zero_iff] at hy0; omega
            · have hz0' : z.degree = 0 := by rw [hz0, map_zero]
              simp only [z, degree_vec2] at hz0'
              rw [degree_eq_add_two] at hdeg_eq1
              omega
  · rintro (((⟨hdeg, hx0_ge⟩ | ⟨hlo, hhi⟩) | ⟨hdeg, hx0_lt⟩) | ⟨hdeg, hx0_lt⟩)
    · have hxS : x ∈ S := (hmemS x).mpr (Or.inr (Or.inr ⟨hdeg, hx0_ge⟩))
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      refine lemma_lowerboundMSG (isPrimaryWeight_degLex 2) (c := vec2 c₁ c₂) hxS hx0 ?_
      rw [primaryWeight_eq_degree_of_ones, primaryWeight_eq_degree_of_ones, degree_vec2]
      exact_mod_cast (by omega : x.degree < 2 * (c₁ + c₂))
    · have hxS : x ∈ S := (hmemS x).mpr (Or.inr (Or.inl (by omega)))
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hlo; omega
      refine lemma_lowerboundMSG (isPrimaryWeight_degLex 2) (c := vec2 c₁ c₂) hxS hx0 ?_
      rw [primaryWeight_eq_degree_of_ones, primaryWeight_eq_degree_of_ones, degree_vec2]
      exact_mod_cast (by omega : x.degree < 2 * (c₁ + c₂))
    · have hxS : x ∈ S := (hmemS x).mpr (Or.inr (Or.inl (by omega)))
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      refine mem_msg.mpr ⟨hxS, hx0, fun y hy z hz hsum ↦ ?_⟩
      by_contra! hne
      have hy_deg : d ≤ y.degree := by
        rcases ((hmemS y).mp hy).resolve_left hne.1 with hgt | ⟨hd, _⟩ <;> omega
      have hz_deg : d ≤ z.degree := by
        rcases ((hmemS z).mp hz).resolve_left hne.2 with hgt | ⟨hd, _⟩ <;> omega
      have hsum_deg : x.degree = y.degree + z.degree := by rw [hsum, map_add]
      have hy_eq : y.degree = d := by omega
      have hz_eq : z.degree = d := by omega
      have hy0_ge : c₁ ≤ y 0 := by
        rcases ((hmemS y).mp hy).resolve_left hne.1 with hgt | ⟨_, hge⟩
        · omega
        · exact hge
      have hz0_ge : c₁ ≤ z 0 := by
        rcases ((hmemS z).mp hz).resolve_left hne.2 with hgt | ⟨_, hge⟩
        · omega
        · exact hge
      have hx0_eq : x 0 = y 0 + z 0 := by rw [hsum, Finsupp.coe_add, Pi.add_apply]
      omega
    · have hxS : x ∈ S := (hmemS x).mpr (Or.inr (Or.inl (by omega)))
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      refine mem_msg.mpr ⟨hxS, hx0, fun y hy z hz hsum ↦ ?_⟩
      by_contra! hne
      have hy_deg : d ≤ y.degree := by
        rcases ((hmemS y).mp hy).resolve_left hne.1 with hgt | ⟨hd, _⟩ <;> omega
      have hz_deg : d ≤ z.degree := by
        rcases ((hmemS z).mp hz).resolve_left hne.2 with hgt | ⟨hd, _⟩ <;> omega
      have hsum_deg : x.degree = y.degree + z.degree := by rw [hsum, map_add]
      have hx0_eq : x 0 = y 0 + z 0 := by rw [hsum, Finsupp.coe_add, Pi.add_apply]
      rcases (by omega : y.degree = d ∨ z.degree = d) with hy_eq | hz_eq
      · have hy0_ge : c₁ ≤ y 0 := by
          rcases ((hmemS y).mp hy).resolve_left hne.1 with hgt | ⟨_, hge⟩
          · omega
          · exact hge
        omega
      · have hz0_ge : c₁ ≤ z 0 := by
          rcases ((hmemS z).mp hz).resolve_left hne.2 with hgt | ⟨_, hge⟩
          · omega
          · exact hge
        omega

/-- The four degree-graded parts (625)–(628) in `prop_propOr2_msg_eq_four_parts` are pairwise
disjoint. -/
theorem prop_propOr2_four_parts_pairwiseDisjoint (c₁ c₂ : ℕ) :
    let A2 : Set (Fin 2 →₀ ℕ) := {x | x.degree = c₁ + c₂ ∧ c₁ ≤ x 0}
    let A3 : Set (Fin 2 →₀ ℕ) :=
      {x | c₁ + c₂ + 1 ≤ x.degree ∧ x.degree ≤ 2 * (c₁ + c₂) - 1}
    let A4 : Set (Fin 2 →₀ ℕ) := {x | x.degree = 2 * (c₁ + c₂) ∧ x 0 < 2 * c₁}
    let A5 : Set (Fin 2 →₀ ℕ) := {x | x.degree = 2 * (c₁ + c₂) + 1 ∧ x 0 < c₁}
    Disjoint A2 A3 ∧ Disjoint A2 A4 ∧ Disjoint A2 A5 ∧
      Disjoint A3 A4 ∧ Disjoint A3 A5 ∧ Disjoint A4 A5 := by
  intro A2 A3 A4 A5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_ <;>
    simp only [A2, A3, A4, A5, Set.mem_ofPred_eq] at hx hy <;>
    omega

/-- Proposition (`propOr2`, minimal generators): for `c = (c₁, c₂)` with `c₁ ≠ 0`, `msg(S_c)`
equals the disjoint union of `[c, 2c)_degLex` and `[(0, 2π(c) + 1), c + (0, π(c) + 1))_degLex`. -/
theorem prop_propOr2_msg (c₁ c₂ : ℕ) (hc₁ : c₁ ≠ 0) :
    msg (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂)) =
      {x : Fin 2 →₀ ℕ |
        ((MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂) ≤
            (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn (2 • vec2 c₁ c₂)) ∨
        ((MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 (2 * (c₁ + c₂) + 1)) ≤
            (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂ + vec2 0 (c₁ + c₂ + 1)))} := by
  rw [prop_propOr2_msg_eq_four_parts c₁ c₂ hc₁]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_propOr2_interval1_iff c₁ c₂ hc₁,
    mem_propOr2_interval2_iff c₁ c₂]
  tauto

/-- Proposition (`propOr2`, embedding dimension): for `c = (c₁, c₂)` with `c₁ ≠ 0`,
`embeddingDim (ordinarySemigroup ⊤ degLex (vec2 c₁ c₂))` equals
`(3 * (c₁ + c₂) ^ 2 + (c₁ + c₂) + 4 * c₁) / 2`. -/
theorem prop_propOr2_embeddingDim (c₁ c₂ : ℕ) (hc₁ : c₁ ≠ 0) :
    embeddingDim (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂)) =
      (3 * (c₁ + c₂) ^ 2 + (c₁ + c₂) + 4 * c₁) / 2 := by
  rw [embeddingDim_def, prop_propOr2_msg_eq_four_parts c₁ c₂ hc₁]
  set d : ℕ := c₁ + c₂
  let A2 : Set (Fin 2 →₀ ℕ) := {x | x.degree = d ∧ c₁ ≤ x 0}
  let A3 : Set (Fin 2 →₀ ℕ) := {x | d + 1 ≤ x.degree ∧ x.degree ≤ 2 * d - 1}
  let A4 : Set (Fin 2 →₀ ℕ) := {x | x.degree = 2 * d ∧ x 0 < 2 * c₁}
  let A5 : Set (Fin 2 →₀ ℕ) := {x | x.degree = 2 * d + 1 ∧ x 0 < c₁}
  have hfin2 : A2.Finite :=
    (Finsupp.finite_of_degree_le (σ := Fin 2) d).subset fun _ h ↦ h.1.le
  have hfin3 : A3.Finite :=
    (Finsupp.finite_of_degree_le (σ := Fin 2) (2 * d - 1)).subset fun _ h ↦ h.2
  have hfin4 : A4.Finite :=
    (Finsupp.finite_of_degree_le (σ := Fin 2) (2 * d)).subset fun _ h ↦ h.1.le
  have hfin5 : A5.Finite :=
    (Finsupp.finite_of_degree_le (σ := Fin 2) (2 * d + 1)).subset fun _ h ↦ h.1.le
  have hdisj23 : Disjoint A2 A3 :=
    Set.disjoint_left.mpr fun _ h2 h3 ↦ by simp only [A2, A3, Set.mem_ofPred_eq] at h2 h3; omega
  have hdisj234 : Disjoint (A2 ∪ A3) A4 := Set.disjoint_left.mpr fun _ h23 h4 ↦ by
    simp only [Set.mem_union, A2, A3, A4, Set.mem_ofPred_eq] at h23 h4; omega
  have hdisj2345 : Disjoint (A2 ∪ A3 ∪ A4) A5 := Set.disjoint_left.mpr fun _ h234 h5 ↦ by
    simp only [Set.mem_union, A2, A3, A4, A5, Set.mem_ofPred_eq] at h234 h5; omega
  change (A2 ∪ A3 ∪ A4 ∪ A5).ncard = (3 * d ^ 2 + d + 4 * c₁) / 2
  rw [Set.ncard_union_eq hdisj2345 ((hfin2.union hfin3).union hfin4) hfin5,
    Set.ncard_union_eq hdisj234 (hfin2.union hfin3) hfin4,
    Set.ncard_union_eq hdisj23 hfin2 hfin3]
  have hA2 : A2.ncard = c₂ + 1 := by
    rw [show A2.ncard = d - c₁ + 1 from ncard_degree_eq_and_ge d c₁ (by omega)]
    omega
  have hA3 : A3.ncard = (2 * d) * (2 * d + 1) / 2 - (d + 1) * (d + 2) / 2 := by
    have hA3_eq : A3 = {x : Fin 2 →₀ ℕ | d + 1 ≤ x.degree ∧ x.degree < 2 * d} := by
      ext x; simp only [A3, Set.mem_ofPred_eq]; omega
    rw [hA3_eq, ncard_degree_interval (d + 1) (2 * d) (by omega)]
  have hA4 : A4.ncard = 2 * c₁ := ncard_degree_eq_and_lt (2 * d) (2 * c₁) (by omega)
  have hA5 : A5.ncard = c₁ := ncard_degree_eq_and_lt (2 * d + 1) c₁ (by omega)
  rw [hA2, hA3, hA4, hA5]
  have h1 : (2 * d) * (2 * d + 1) / 2 = d * (2 * d + 1) := by
    have hmul : (2 * d) * (2 * d + 1) = (d * (2 * d + 1)) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ (by decide)]
  rw [h1]
  have heven_d : ∃ q : ℕ, (d + 1) * (d + 2) = 2 * q := by
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(2 * k + 1) * (k + 1), by rw [hk]; ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by rw [hk]; ring⟩
  obtain ⟨q, hq⟩ := heven_d
  have hq_div : (d + 1) * (d + 2) / 2 = q := by
    rw [hq, Nat.mul_div_cancel_left q (by decide)]
  rw [hq_div]
  have hd1 : 1 ≤ d := by omega
  have hle_q : q ≤ d * (2 * d + 1) := by
    have h2 : 2 * q ≤ 2 * (d * (2 * d + 1)) := by
      rw [← hq]
      nlinarith
    omega
  have hdouble :
      2 * (c₂ + 1 + (d * (2 * d + 1) - q) + 2 * c₁ + c₁) = 3 * d ^ 2 + d + 4 * c₁ := by
    zify [hle_q]
    have hd : (d : ℤ) = (c₁ : ℤ) + (c₂ : ℤ) := by exact_mod_cast rfl
    have hqZ : (2 : ℤ) * (q : ℤ) = ((d : ℤ) + 1) * ((d : ℤ) + 2) := by exact_mod_cast hq.symm
    linarith [hd, hqZ]
  rw [← hdouble, Nat.mul_div_cancel_left _ (by decide)]

/-- Remark (`e(S_c)coin`): setting `c₁ = 0` in the general embedding-dimension formula recovers
`c₂ * (3 * c₂ + 1) / 2`. -/
theorem remark_e_coincide (c₂ : ℕ) :
    (3 * (0 + c₂) ^ 2 + (0 + c₂) + 4 * 0) / 2 = c₂ * (3 * c₂ + 1) / 2 := by
  ring_nf

/-- Unified embedding dimension formula for any proper ordinary `ℕ²`-semigroup under `degLex`. -/
theorem embeddingDim_ordinary_top_degLex (c₁ c₂ : ℕ) (hc : vec2 c₁ c₂ ≠ 0) :
    embeddingDim (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂)) =
      (3 * (c₁ + c₂) ^ 2 + (c₁ + c₂) + 4 * c₁) / 2 := by
  by_cases hc₁ : c₁ = 0
  · subst hc₁
    have hc₂ : c₂ ≠ 0 := fun h0 ↦ hc (by simp [h0])
    rw [prop_propOR0_embeddingDim c₂ hc₂, remark_e_coincide]
  · exact prop_propOr2_embeddingDim c₁ c₂ hc₁

end TwoDimDegLexMsg

/-! ### Generalized and Extended Wilf conjectures for ordinary `ℕ²`-semigroups (`degLex`) -/

section WilfAndExample

/-- Proposition (`propAUX`): for `0 < p`, the Generalized Wilf inequality for `S ⊆ ⊤` implies the
Extended Wilf condition for `S` relative to `⊤` under any monomial order `m` with finite initial
segments. -/
theorem prop_propAUX {p : ℕ} (hp : 0 < p) {S : AddSubmonoid (Fin p →₀ ℕ)}
    (m : MonomialOrder (Fin p)) (hfin : HasFiniteInitialSegments ⊤ m)
    (hS : IsConeSemigroup ⊤ S) (hW : SatisfiesGeneralizedWilf S) :
    SatisfiesExtendedWilf ⊤ S m :=
  hW.satisfiesExtendedWilf hp m hfin hS

/-- Corollary (`coroORWilf`): every ordinary `ℕ²`-semigroup under `degLex` satisfies both the
Generalized Wilf Conjecture and the Extended Wilf Conjecture. -/
theorem coro_coroORWilf {S : AddSubmonoid (Fin 2 →₀ ℕ)}
    (hord : IsOrdinaryConeSemigroup ⊤ S (MonomialOrder.degLex (σ := Fin 2))) :
    SatisfiesGeneralizedWilf S ∧
      SatisfiesExtendedWilf ⊤ S (MonomialOrder.degLex (σ := Fin 2)) := by
  let m := MonomialOrder.degLex (σ := Fin 2)
  have hS : IsConeSemigroup ⊤ S := hord.isConeSemigroup
  by_cases htop : S = ⊤
  · subst htop
    exact ⟨satisfiesGeneralizedWilf_top, satisfiesExtendedWilf_self ⊤ m⟩
  · have hF : HasFrobenius ⊤ S := hasFrobenius_iff_lt.mpr ⟨hS, lt_of_le_of_ne hS.le htop⟩
    obtain ⟨c, -, hSc⟩ := hord.ordinarySemigroup
    set c₁ : ℕ := c 0
    set c₂ : ℕ := c 1
    have hc_eq : c = vec2 c₁ c₂ := eq_vec2 c
    rw [hc_eq] at hSc
    subst hSc
    have hc0 : vec2 c₁ c₂ ≠ 0 := fun h0 ↦ by
      rw [h0, ordinarySemigroup_zero] at htop
      exact htop rfl
    have hab : 1 < c₁ + c₂ ∨ (c₁ + c₂ = 1 ∧ 0 < c₁) := by
      by_contra hnot
      have hpos : 0 < c₁ + c₂ := by
        by_contra h0
        exact hc0 (vec2_eq_zero_iff.mpr ⟨by omega, by omega⟩)
      have hc01 : c₁ = 0 ∧ c₂ = 1 := by omega
      apply htop
      rw [hc01.1, hc01.2, eq_top_iff]
      intro x _
      by_cases hx0 : x = 0
      · exact hx0 ▸ AddSubmonoid.zero_mem _
      · refine mem_ordinarySemigroup.mpr (Or.inr ⟨trivial, ?_⟩)
        conv_rhs => rw [eq_vec2 x]
        rw [degLex_vec2_le_iff]
        have hxpos : 0 < x 0 + x 1 := by
          by_contra hx0'
          exact hx0 (eq_vec2 x ▸ vec2_eq_zero_iff.mpr ⟨by omega, by omega⟩)
        omega
    have hγ :
        gapDominatedCount (ordinarySemigroup ⊤ m (vec2 c₁ c₂)) =
          (c₁ + c₂) * (c₁ + c₂ + 1) / 2 + c₁ :=
      gapDominatedCount_ordinarySemigroup_top_degLex_vec2 hab
    have hν_set : gapDominatedSemigroupSet (ordinarySemigroup ⊤ m (vec2 c₁ c₂)) = {0} := by
      ext x
      rw [mem_gapDominatedSemigroupSet, gapDominatedSet_ordinarySemigroup_top hF]
      simp only [Set.mem_ofPred_eq, mem_ordinarySemigroup, AddSubmonoid.mem_top, true_and,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hlt, hx⟩ ↦ hx.elim id fun hle ↦ (not_lt_of_ge hle hlt).elim, fun hx0 ↦ ?_⟩
      subst hx0
      exact ⟨by rw [map_zero]; exact zero_toSyn_lt hc0, Or.inl rfl⟩
    have hν : gapDominatedSemigroupCount (ordinarySemigroup ⊤ m (vec2 c₁ c₂)) = 1 := by
      rw [gapDominatedSemigroupCount_def, hν_set, Set.ncard_singleton]
    have he :
        embeddingDim (ordinarySemigroup ⊤ m (vec2 c₁ c₂)) =
          (3 * (c₁ + c₂) ^ 2 + (c₁ + c₂) + 4 * c₁) / 2 :=
      embeddingDim_ordinary_top_degLex c₁ c₂ hc0
    have hGW : SatisfiesGeneralizedWilf (ordinarySemigroup ⊤ m (vec2 c₁ c₂)) := by
      rw [satisfiesGeneralizedWilf_def, hγ, hν, he, one_mul]
      set d : ℕ := c₁ + c₂
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
      have hdiv : 2 * (d * (d + 1) / 2) ≤ d * (d + 1) := Nat.mul_div_le (d * (d + 1)) 2
      have hd2 : d ≤ d ^ 2 := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · rw [hd0]; simp
        · nlinarith
      nlinarith
    exact ⟨hGW, prop_propAUX (by decide) m (hasFiniteInitialSegments_degLex ⊤) hS hGW⟩

/-- Section 4 example: for `c = (7, 3)`, the embedding dimension of `S_c` under `degLex`
is `169`. -/
theorem example_ordinary_7_3 :
    embeddingDim (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 7 3)) = 169 := by
  rw [prop_propOr2_embeddingDim 7 3 (by decide)]
  norm_num

/-- Section 4 example (`msg` decomposition): for `c = (7, 3)`, `msg(S_c)` equals
`[(7, 3), (14, 6))_degLex ⊔ [(0, 21), (7, 14))_degLex`. -/
theorem example_ordinary_7_3_msg :
    msg (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 7 3)) =
      {x : Fin 2 →₀ ℕ |
        ((MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 7 3) ≤
            (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 14 6)) ∨
        ((MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 21) ≤
            (MonomialOrder.degLex (σ := Fin 2)).toSyn x ∧
          (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
            (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 7 14))} := by
  rw [prop_propOr2_msg 7 3 (by decide)]
  have h1 : 2 • vec2 7 3 = vec2 14 6 := by simp
  have h2 : vec2 7 3 + vec2 0 (7 + 3 + 1) = vec2 7 14 := by simp
  simp only [h1, h2, show 2 * (7 + 3) + 1 = 21 by decide]

end WilfAndExample

end Papers.arxiv_2409_06376
