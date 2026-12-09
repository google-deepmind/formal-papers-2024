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

public import PaperLib.Algebra.AffineMonoid.ConeSemigroup.MonomialInvariants

/-!
# Generalized and Extended Wilf Conjectures for Cone Semigroups

This module develops gap-dominated sets and counts for generalized numerical semigroups
`S ⊆ ⊤ ⊆ Fin p →₀ ℕ`, formulates both the Generalized Wilf Conjecture for generalized numerical
semigroups and the Extended Wilf Conjecture for `C`-semigroups in arbitrary affine integer cones
`C ⊆ Fin p →₀ ℕ`, proves that the Generalized Wilf inequality implies the Extended Wilf
inequality on `⊤ = ℕ^p`, and verifies base cases including ordinary semigroups under `degLex`
and a non-trivial two-dimensional witness.

## Main declarations

- `ConeSemigroup.gapDominatedSet`, `ConeSemigroup.gapDominatedCount`,
  `ConeSemigroup.gapDominatedSemigroupSet`, `ConeSemigroup.gapDominatedSemigroupCount`:
  the order-ideal closure `γ`-set `{x | ∃ h ∈ gaps ⊤ S, x ≤ h}`, its semigroup trace `ν`-set
  `gapDominatedSet S ∩ S`, their cardinalities `γ(S)` and `ν(S)`, finiteness, the partition
  `gapDominatedCount S = gapDominatedSemigroupCount S + genus ⊤ S`, and the comparison
  `gapDominatedSemigroupCount S ≤ smallCount ⊤ S m`.
- `ConeSemigroup.SatisfiesGeneralizedWilf`, `ConeSemigroup.GeneralizedWilfConjecture`:
  the Generalized Wilf inequality `p * gapDominatedCount S ≤ gapDominatedSemigroupCount S * e(S)`
  and the Generalized Wilf Conjecture for `0 < p`.
- `ConeSemigroup.SatisfiesExtendedWilf`, `ConeSemigroup.ExtendedWilfConjecture`:
  the Extended Wilf condition `S = C ∨ frobeniusRank C m (frobenius C S m) + 1 ≤ n(S) * e(S)`
  and the Extended Wilf Conjecture over affine integer cones `C`.
- `ConeSemigroup.SatisfiesGeneralizedWilf.satisfiesExtendedWilf`,
  `ConeSemigroup.GeneralizedWilfConjecture.satisfiesExtendedWilf_top`:
  implication from Generalized Wilf to Extended Wilf on `⊤`.
- `ConeSemigroup.gapDominatedSet_deltaOrdinary_top`,
  `ConeSemigroup.gapDominatedCount_deltaOrdinary_top`,
  `ConeSemigroup.gapDominatedSet_ordinarySemigroup_top`,
  `ConeSemigroup.gapDominatedCount_ordinarySemigroup_top_degLex_vec2`,
  `ConeSemigroup.satisfiesGeneralizedWilf_deltaOrdinary_top_degLex_vec2_zero_one`:
  ordinary semigroup specializations and a two-dimensional non-trivial witness.
-/

public section

namespace ConeSemigroup

/-! ### Gap-dominated sets and counting invariants `γ(S)` and `ν(S)` -/

section GapDominated

variable {p : ℕ}

/-- The set of lattice points in `Fin p →₀ ℕ` componentwise dominated by at least one gap of
`S` in `⊤`. -/
def gapDominatedSet (S : AddSubmonoid (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ) :=
  {x | ∃ h ∈ gaps ⊤ S, x ≤ h}

/-- Explicit set-builder unfolding of `gapDominatedSet`. -/
theorem gapDominatedSet_def (S : AddSubmonoid (Fin p →₀ ℕ)) :
    gapDominatedSet S = {x | ∃ h ∈ gaps ⊤ S, x ≤ h} := by rfl

/-- Membership characterization for `gapDominatedSet`. -/
@[simp]
theorem mem_gapDominatedSet {S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} :
    x ∈ gapDominatedSet S ↔ ∃ h ∈ gaps ⊤ S, x ≤ h := by rfl

/-- Every gap of `S` in `⊤` belongs to `gapDominatedSet S`. -/
theorem gaps_subset_gapDominatedSet (S : AddSubmonoid (Fin p →₀ ℕ)) :
    gaps ⊤ S ⊆ gapDominatedSet S :=
  fun h hh ↦ (mem_gapDominatedSet).mpr ⟨h, hh, le_rfl⟩

/-- For any generalized numerical semigroup `S` in `⊤`, `gapDominatedSet S` is finite. -/
theorem finite_gapDominatedSet {S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup ⊤ S) :
    (gapDominatedSet S).Finite := by
  refine (hS.finite_gaps.biUnion fun h _ ↦ finite_coneBox ⊤ h).subset ?_
  intro x hx
  obtain ⟨h, hh, hxh⟩ := mem_gapDominatedSet.mp hx
  exact Set.mem_biUnion hh (by simp [hxh])

/-- The gap-dominated set of the full orthant `⊤` is empty. -/
@[simp]
theorem gapDominatedSet_top :
    gapDominatedSet (⊤ : AddSubmonoid (Fin p →₀ ℕ)) = ∅ := by
  ext x; simp

/-- The count `γ(S)` of elements of `Fin p →₀ ℕ` componentwise dominated by a gap of `S`. -/
noncomputable def gapDominatedCount (S : AddSubmonoid (Fin p →₀ ℕ)) : ℕ :=
  (gapDominatedSet S).ncard

/-- Explicit unfolding of `gapDominatedCount`. -/
theorem gapDominatedCount_def (S : AddSubmonoid (Fin p →₀ ℕ)) :
    gapDominatedCount S = (gapDominatedSet S).ncard := by rfl

/-- The gap-dominated count of the full orthant `⊤` is `0`. -/
@[simp]
theorem gapDominatedCount_top :
    gapDominatedCount (⊤ : AddSubmonoid (Fin p →₀ ℕ)) = 0 := by
  simp [gapDominatedCount_def]

/-- The set `gapDominatedSet S ∩ S` of semigroup elements dominated by at least one gap of `S`. -/
noncomputable def gapDominatedSemigroupSet (S : AddSubmonoid (Fin p →₀ ℕ)) :
    Set (Fin p →₀ ℕ) :=
  gapDominatedSet S ∩ (S : Set (Fin p →₀ ℕ))

/-- Explicit intersection unfolding of `gapDominatedSemigroupSet`. -/
theorem gapDominatedSemigroupSet_def (S : AddSubmonoid (Fin p →₀ ℕ)) :
    gapDominatedSemigroupSet S = gapDominatedSet S ∩ (S : Set (Fin p →₀ ℕ)) := by rfl

/-- Membership characterization for `gapDominatedSemigroupSet`. -/
@[simp]
theorem mem_gapDominatedSemigroupSet {S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} :
    x ∈ gapDominatedSemigroupSet S ↔ x ∈ gapDominatedSet S ∧ x ∈ S := by rfl

/-- For any generalized numerical semigroup `S` in `⊤`, `gapDominatedSemigroupSet S` is finite. -/
theorem finite_gapDominatedSemigroupSet {S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup ⊤ S) : (gapDominatedSemigroupSet S).Finite := by
  rw [gapDominatedSemigroupSet_def]
  exact (finite_gapDominatedSet hS).inter_of_left _

/-- The gap-dominated semigroup trace of the full orthant `⊤` is empty. -/
@[simp]
theorem gapDominatedSemigroupSet_top :
    gapDominatedSemigroupSet (⊤ : AddSubmonoid (Fin p →₀ ℕ)) = ∅ := by
  ext x; simp

/-- The count `ν(S)` of elements of `S` componentwise dominated by a gap of `S`. -/
noncomputable def gapDominatedSemigroupCount (S : AddSubmonoid (Fin p →₀ ℕ)) : ℕ :=
  (gapDominatedSemigroupSet S).ncard

/-- Explicit unfolding of `gapDominatedSemigroupCount`. -/
theorem gapDominatedSemigroupCount_def (S : AddSubmonoid (Fin p →₀ ℕ)) :
    gapDominatedSemigroupCount S = (gapDominatedSemigroupSet S).ncard := by rfl

/-- The gap-dominated semigroup count of the full orthant `⊤` is `0`. -/
@[simp]
theorem gapDominatedSemigroupCount_top :
    gapDominatedSemigroupCount (⊤ : AddSubmonoid (Fin p →₀ ℕ)) = 0 := by
  simp [gapDominatedSemigroupCount_def]

/-- Partition of `gapDominatedSet S` into `gapDominatedSemigroupSet S` and `gaps ⊤ S`. -/
theorem gapDominatedSet_eq_union (S : AddSubmonoid (Fin p →₀ ℕ)) :
    gapDominatedSet S = gapDominatedSemigroupSet S ∪ gaps ⊤ S := by
  ext x
  simp only [Set.mem_union, mem_gapDominatedSemigroupSet, mem_gaps, AddSubmonoid.mem_top,
    true_and]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hxS : x ∈ S
    · exact Or.inl ⟨hx, hxS⟩
    · exact Or.inr hxS
  · rintro (⟨hx, _⟩ | hx)
    · exact hx
    · exact gaps_subset_gapDominatedSet S ⟨trivial, hx⟩

/-- `gapDominatedSemigroupSet S` and `gaps ⊤ S` are disjoint. -/
theorem disjoint_gapDominatedSemigroupSet_gaps (S : AddSubmonoid (Fin p →₀ ℕ)) :
    Disjoint (gapDominatedSemigroupSet S) (gaps ⊤ S) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    (mem_gaps.mp hx₂).2 (mem_gapDominatedSemigroupSet.mp hx₁).2

/-- Counting identity `γ(S) = ν(S) + g(S)` for every generalized numerical semigroup `S` in
`⊤`. -/
theorem gapDominatedCount_eq_add_genus {S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup ⊤ S) :
    gapDominatedCount S = gapDominatedSemigroupCount S + genus ⊤ S := by
  rw [gapDominatedCount_def, gapDominatedSemigroupCount_def, genus_def,
    gapDominatedSet_eq_union S]
  exact Set.ncard_union_eq (disjoint_gapDominatedSemigroupSet_gaps S)
    (finite_gapDominatedSemigroupSet hS) hS.finite_gaps

/-- Every gap-dominated semigroup element lies in `smallElements ⊤ S m` for any monomial order
`m`. -/
theorem gapDominatedSemigroupSet_subset_smallElements {S : AddSubmonoid (Fin p →₀ ℕ)}
    (m : MonomialOrder (Fin p)) (hF : HasFrobenius ⊤ S) :
    gapDominatedSemigroupSet S ⊆ smallElements ⊤ S m := by
  intro x hx
  rw [mem_gapDominatedSemigroupSet, mem_gapDominatedSet] at hx
  obtain ⟨⟨h, hh, hxh⟩, hxS⟩ := hx
  rw [mem_smallElements]
  refine ⟨hxS, lt_of_le_of_ne ?_ fun heq ↦ ?_⟩
  · exact (m.toSyn_monotone hxh).trans (le_frobenius_of_mem_gaps hF hh)
  · exact (frobenius_mem_gaps hF).2 (m.toSyn.injective heq ▸ hxS)

/-- Every generalized numerical semigroup `S` with Frobenius element satisfies `ν(S) ≤ n(S)`
with respect to any monomial order `m` having finite initial segments on `⊤`. -/
theorem gapDominatedSemigroupCount_le_smallCount {S : AddSubmonoid (Fin p →₀ ℕ)}
    (m : MonomialOrder (Fin p)) (hfin : HasFiniteInitialSegments ⊤ m) (hF : HasFrobenius ⊤ S) :
    gapDominatedSemigroupCount S ≤ smallCount ⊤ S m := by
  rw [gapDominatedSemigroupCount_def, smallCount_def]
  exact Set.ncard_le_ncard (gapDominatedSemigroupSet_subset_smallElements m hF)
    (finite_smallElements hfin hF)

end GapDominated

/-! ### Generalized and Extended Wilf predicates and open conjectures -/

section WilfStatements

variable {p : ℕ}

/-- A submonoid `S ⊆ Fin p →₀ ℕ` satisfies the Generalized Wilf inequality if
`p * γ(S) ≤ ν(S) * e(S)`. -/
def SatisfiesGeneralizedWilf (S : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  p * gapDominatedCount S ≤ gapDominatedSemigroupCount S * embeddingDim S

/-- Explicit unfolding of `SatisfiesGeneralizedWilf`. -/
theorem satisfiesGeneralizedWilf_def (S : AddSubmonoid (Fin p →₀ ℕ)) :
    SatisfiesGeneralizedWilf S ↔
      p * gapDominatedCount S ≤ gapDominatedSemigroupCount S * embeddingDim S := by rfl

/-- The full orthant `⊤` satisfies the Generalized Wilf inequality trivially (`0 ≤ 0`). -/
@[simp]
theorem satisfiesGeneralizedWilf_top :
    SatisfiesGeneralizedWilf (⊤ : AddSubmonoid (Fin p →₀ ℕ)) := by
  rw [satisfiesGeneralizedWilf_def, gapDominatedCount_top, gapDominatedSemigroupCount_top]
  simp

/-- The Generalized Wilf Conjecture (Cisto, DiPasquale, Failla et al., *Semigroup Forum* 101
(2020), Conjecture 2.8): every generalized numerical semigroup `S ⊆ ℕ^p` (`0 < p`) satisfies
`p * γ(S) ≤ ν(S) * e(S)`. -/
def GeneralizedWilfConjecture : Prop :=
  ∀ (p : ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)), 0 < p → IsConeSemigroup ⊤ S →
    SatisfiesGeneralizedWilf S

/-- Explicit unfolding of `GeneralizedWilfConjecture`. -/
theorem generalizedWilfConjecture_def :
    GeneralizedWilfConjecture ↔
      ∀ (p : ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)), 0 < p → IsConeSemigroup ⊤ S →
        SatisfiesGeneralizedWilf S := by rfl

/-- A submonoid `S ⊆ C` satisfies the Extended Wilf condition for `m` if `S = C` or
`frobeniusRank C m (frobenius C S m) + 1 ≤ smallCount C S m * embeddingDim S`. -/
def SatisfiesExtendedWilf (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : Prop :=
  S = C ∨ frobeniusRank C m (frobenius C S m) + 1 ≤ smallCount C S m * embeddingDim S

/-- Explicit unfolding of `SatisfiesExtendedWilf`. -/
theorem satisfiesExtendedWilf_def (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) :
    SatisfiesExtendedWilf C S m ↔
      S = C ∨ frobeniusRank C m (frobenius C S m) + 1 ≤ smallCount C S m * embeddingDim S := by
  rfl

/-- Every cone `C` satisfies the Extended Wilf condition relative to itself. -/
@[simp]
theorem satisfiesExtendedWilf_self (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : SatisfiesExtendedWilf C C m := by
  rw [satisfiesExtendedWilf_def]; exact Or.inl rfl

/-- When `S` has a Frobenius element in `C`, `SatisfiesExtendedWilf C S m` reduces to the
rank-count inequality `frobeniusRank C m (frobenius C S m) + 1 ≤ smallCount C S m * e(S)`. -/
theorem satisfiesExtendedWilf_of_hasFrobenius {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) :
    SatisfiesExtendedWilf C S m ↔
      frobeniusRank C m (frobenius C S m) + 1 ≤ smallCount C S m * embeddingDim S := by
  rw [satisfiesExtendedWilf_def]
  exact or_iff_right (hasFrobenius_iff_lt.mp hF).2.ne

/-- The Extended Wilf Conjecture (García-García, Marín-Aragón, Vigneron-Tenorio,
*Semigroup Forum* 96 (2018), Conjecture 14): for every affine integer cone `C ⊆ ℕ^p`, every
monomial order `m` with finite initial segments on `C`, and every `C`-semigroup `S`,
`SatisfiesExtendedWilf C S m` holds. -/
def ExtendedWilfConjecture.{u} : Prop :=
  ∀ (p : ℕ) (C S : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C]
    (m : MonomialOrder.{0, u} (Fin p)), HasFiniteInitialSegments C m → IsConeSemigroup C S →
    SatisfiesExtendedWilf C S m

/-- Explicit unfolding of `ExtendedWilfConjecture`. -/
theorem extendedWilfConjecture_def.{u} :
    ExtendedWilfConjecture.{u} ↔
      ∀ (p : ℕ) (C S : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C]
        (m : MonomialOrder.{0, u} (Fin p)), HasFiniteInitialSegments C m →
        IsConeSemigroup C S → SatisfiesExtendedWilf C S m := by rfl

end WilfStatements

/-! ### Generalized Wilf implies Extended Wilf and base cases -/

section ImplicationAndBaseCases

/-- For `0 < p`, the Generalized Wilf inequality for `S ⊆ ⊤` implies the Extended Wilf
condition for `S` relative to `⊤` under any monomial order `m` with finite initial segments. -/
theorem SatisfiesGeneralizedWilf.satisfiesExtendedWilf {p : ℕ} (hp : 0 < p)
    {S : AddSubmonoid (Fin p →₀ ℕ)} (m : MonomialOrder (Fin p))
    (hfin : HasFiniteInitialSegments ⊤ m) (hS : IsConeSemigroup ⊤ S)
    (hW : SatisfiesGeneralizedWilf S) : SatisfiesExtendedWilf ⊤ S m := by
  by_cases htop : S = ⊤
  · exact htop ▸ satisfiesExtendedWilf_self ⊤ m
  · have hF : HasFrobenius ⊤ S := hasFrobenius_iff_lt.mpr ⟨hS, lt_of_le_of_ne hS.le htop⟩
    rw [satisfiesExtendedWilf_of_hasFrobenius hF]
    have hfg : S.FG := hS.fg IsAffineIntegerCone.fg
    have hSne : S ≠ ⊥ := fun hbot ↦ by
      have h2fS : 2 • frobenius ⊤ S m ∈ S := (frobenius_mem_specialGaps (m := m) hF).2.1
      have h2f0 : 2 • frobenius ⊤ S m = 0 := AddSubmonoid.mem_bot.mp (hbot ▸ h2fS)
      rw [two_nsmul, add_eq_zero] at h2f0
      exact frobenius_ne_zero (m := m) hF h2f0.1
    have he : 1 ≤ embeddingDim S := (embeddingDim_pos_iff hfg).mpr hSne
    have hν_le : gapDominatedSemigroupCount S ≤ smallCount ⊤ S m :=
      gapDominatedSemigroupCount_le_smallCount m hfin hF
    have hγ : gapDominatedCount S = gapDominatedSemigroupCount S + genus ⊤ S :=
      gapDominatedCount_eq_add_genus hS
    have hcnt : smallCount ⊤ S m + genus ⊤ S = frobeniusRank ⊤ m (frobenius ⊤ S m) + 1 :=
      smallCount_add_genus hfin hF
    set k : ℕ := smallCount ⊤ S m - gapDominatedSemigroupCount S
    have hsmall : smallCount ⊤ S m = gapDominatedSemigroupCount S + k := by omega
    have hW' : p * gapDominatedCount S ≤ gapDominatedSemigroupCount S * embeddingDim S :=
      (satisfiesGeneralizedWilf_def S).mp hW
    calc
      frobeniusRank ⊤ m (frobenius ⊤ S m) + 1
          = gapDominatedCount S + k := by omega
      _ ≤ p * gapDominatedCount S + k * embeddingDim S :=
          add_le_add (Nat.le_mul_of_pos_left _ hp) (Nat.le_mul_of_pos_right _ he)
      _ ≤ gapDominatedSemigroupCount S * embeddingDim S + k * embeddingDim S :=
          add_le_add hW' le_rfl
      _ = (gapDominatedSemigroupCount S + k) * embeddingDim S := (add_mul _ _ _).symm
      _ = smallCount ⊤ S m * embeddingDim S := by rw [← hsmall]

/-- The Generalized Wilf Conjecture implies the Extended Wilf condition for every
generalized numerical semigroup `S ⊆ ⊤` and every monomial order `m` with finite initial
segments on `⊤`. -/
theorem GeneralizedWilfConjecture.satisfiesExtendedWilf_top
    (hGW : GeneralizedWilfConjecture) {p : ℕ} {S : AddSubmonoid (Fin p →₀ ℕ)}
    (m : MonomialOrder (Fin p)) (hfin : HasFiniteInitialSegments ⊤ m)
    (hS : IsConeSemigroup ⊤ S) : SatisfiesExtendedWilf ⊤ S m := by
  by_cases hp : 0 < p
  · exact ((generalizedWilfConjecture_def.mp hGW) p S hp hS).satisfiesExtendedWilf hp m hfin hS
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    have htop : S = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx0 : x = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
      exact hx0 ▸ S.zero_mem
    exact htop ▸ satisfiesExtendedWilf_self ⊤ m

variable {p : ℕ}

/-- For nonzero `f`, the gap-dominated set of `deltaOrdinary ⊤ m f` equals the initial segment
`{x | m.toSyn x ≤ m.toSyn f}`. -/
theorem gapDominatedSet_deltaOrdinary_top {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ}
    (hf0 : f ≠ 0) :
    gapDominatedSet (deltaOrdinary ⊤ m f) = {x : Fin p →₀ ℕ | m.toSyn x ≤ m.toSyn f} := by
  ext x
  rw [mem_gapDominatedSet, gaps_deltaOrdinary]
  simp only [AddSubmonoid.mem_top, true_and, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h, ⟨_, hhf⟩, hxh⟩ ↦ (m.toSyn_monotone hxh).trans hhf, fun hxf ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨f, ⟨hf0, le_rfl⟩, fun _ ↦ Nat.zero_le _⟩
  · exact ⟨x, ⟨hx0, hxf⟩, le_rfl⟩

/-- For nonzero `f`, the gap-dominated semigroup trace of `deltaOrdinary ⊤ m f` is `{0}`. -/
theorem gapDominatedSemigroupSet_deltaOrdinary_top {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ}
    (hf0 : f ≠ 0) :
    gapDominatedSemigroupSet (deltaOrdinary ⊤ m f) = {0} := by
  ext x
  simp only [mem_gapDominatedSemigroupSet, gapDominatedSet_deltaOrdinary_top hf0,
    Set.mem_ofPred_eq, mem_deltaOrdinary, AddSubmonoid.mem_top, true_and,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hxf, hx⟩ ↦ hx.elim id fun hfx ↦ (not_lt_of_ge hxf hfx).elim, fun hx0 ↦ ?_⟩
  subst hx0
  exact ⟨by rw [map_zero]; exact m.zero_le _, Or.inl rfl⟩

/-- For nonzero `f`, the gap-dominated semigroup count of `deltaOrdinary ⊤ m f` is `1`. -/
theorem gapDominatedSemigroupCount_deltaOrdinary_top {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hf0 : f ≠ 0) :
    gapDominatedSemigroupCount (deltaOrdinary ⊤ m f) = 1 := by
  rw [gapDominatedSemigroupCount_def, gapDominatedSemigroupSet_deltaOrdinary_top hf0,
    Set.ncard_singleton]

/-- For nonzero `f` and `HasFiniteInitialSegments ⊤ m`, `gapDominatedCount (deltaOrdinary ⊤ m f)`
equals `frobeniusRank ⊤ m f + 1`. -/
theorem gapDominatedCount_deltaOrdinary_top {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments ⊤ m) {f : Fin p →₀ ℕ} (hf0 : f ≠ 0) :
    gapDominatedCount (deltaOrdinary ⊤ m f) = frobeniusRank ⊤ m f + 1 := by
  rw [gapDominatedCount_eq_add_genus (isConeSemigroup_deltaOrdinary hfin trivial),
    gapDominatedSemigroupCount_deltaOrdinary_top hf0, genus_deltaOrdinary hfin trivial hf0,
    add_comm]

/-- Whenever `ordinarySemigroup ⊤ m c` has a Frobenius element in `⊤`, its gap-dominated set
equals `{x | m.toSyn x < m.toSyn c}`. -/
theorem gapDominatedSet_ordinarySemigroup_top {m : MonomialOrder (Fin p)} {c : Fin p →₀ ℕ}
    (hF : HasFrobenius ⊤ (ordinarySemigroup ⊤ m c)) :
    gapDominatedSet (ordinarySemigroup ⊤ m c) = {x : Fin p →₀ ℕ | m.toSyn x < m.toSyn c} := by
  ext x
  simp only [mem_gapDominatedSet, mem_gaps, AddSubmonoid.mem_top, true_and,
    mem_ordinarySemigroup, not_or, not_le, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h, ⟨_, hh_lt⟩, hxh⟩ ↦ lt_of_le_of_lt (m.toSyn_monotone hxh) hh_lt,
    fun hx_lt ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨h, hh⟩ := hF.nonempty_gaps
    simp only [mem_gaps, AddSubmonoid.mem_top, true_and, mem_ordinarySemigroup, not_or,
      not_le] at hh
    exact ⟨h, hh, fun _ ↦ Nat.zero_le _⟩
  · exact ⟨x, ⟨hx0, hx_lt⟩, le_rfl⟩

/-- Whenever `ordinarySemigroup ⊤ m c` has a Frobenius element in `⊤`, `gapDominatedCount`
equals the cardinality of `{x | m.toSyn x < m.toSyn c}`. -/
theorem gapDominatedCount_ordinarySemigroup_top_eq_ncard_lt {m : MonomialOrder (Fin p)}
    {c : Fin p →₀ ℕ} (hF : HasFrobenius ⊤ (ordinarySemigroup ⊤ m c)) :
    gapDominatedCount (ordinarySemigroup ⊤ m c) =
      ({x : Fin p →₀ ℕ | m.toSyn x < m.toSyn c}).ncard := by
  rw [gapDominatedCount_def, gapDominatedSet_ordinarySemigroup_top hF]

/-- Explicit `degLex` formula for `gapDominatedCount` of `ordinarySemigroup ⊤ degLex (vec2 a b)`
whenever `vec2 0 1 < vec2 a b` in `degLex`. -/
theorem gapDominatedCount_ordinarySemigroup_top_degLex_vec2 {a b : ℕ}
    (hab : 1 < a + b ∨ (a + b = 1 ∧ 0 < a)) :
    gapDominatedCount
        (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 a b)) =
      (a + b) * (a + b + 1) / 2 + a := by
  have hlt : (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 1) <
      (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 a b) := by
    rw [degLex_vec2_lt_iff]; omega
  have hF :
      HasFrobenius ⊤ (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 a b)) :=
    (hasFrobenius_def _ _).mpr
      ⟨isConeSemigroup_ordinarySemigroup (hasFiniteInitialSegments_degLex ⊤) trivial,
        ⟨vec2 0 1, by simp [hlt]⟩⟩
  rw [gapDominatedCount_ordinarySemigroup_top_eq_ncard_lt hF, ncard_lt_top_degLex_vec2]

private lemma mem_deltaOrdinary_top_degLex_vec2_zero_one {x : Fin 2 →₀ ℕ} :
    x ∈ deltaOrdinary ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 0 1) ↔ x ≠ vec2 0 1 := by
  simp only [mem_deltaOrdinary, AddSubmonoid.mem_top, true_and]
  have hlt_iff :
      (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 1) <
        (MonomialOrder.degLex (σ := Fin 2)).toSyn x ↔
      1 < x 0 + x 1 ∨ (1 = x 0 + x 1 ∧ 0 < x 0) := by
    conv_lhs => rw [eq_vec2 x]
    rw [degLex_vec2_lt_iff, zero_add]
  rw [hlt_iff]
  constructor
  · rintro (rfl | h) h01
    · exact absurd h01.symm (by simp)
    · rw [h01, vec2_apply_zero, vec2_apply_one] at h; omega
  · intro hne
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · refine Or.inr ?_
      have hx_pos : 0 < x 0 + x 1 := by
        by_contra h0; exact hx0 (eq_vec2 x ▸ vec2_eq_zero_iff.mpr ⟨by omega, by omega⟩)
      by_cases hsum : x 0 + x 1 = 1
      · refine Or.inr ⟨hsum.symm, ?_⟩
        by_contra hx0_le
        apply hne
        rw [eq_vec2 x]; simp only [vec2_inj]; omega
      · exact Or.inl (by omega)

private lemma mem_msg_deltaOrdinary_top_degLex_vec2_zero_one {a b : ℕ}
    (hab : (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3)) :
    vec2 a b ∈ msg (deltaOrdinary ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 0 1)) := by
  refine ⟨mem_deltaOrdinary_top_degLex_vec2_zero_one.mpr (by simp only [ne_eq, vec2_inj]; omega),
    by simp only [ne_eq, vec2_eq_zero_iff]; omega, fun y hy z hz hsum ↦ ?_⟩
  rw [mem_deltaOrdinary_top_degLex_vec2_zero_one] at hy hz
  have hy01 : y 0 ≠ 0 ∨ y 1 ≠ 1 :=
    not_and_or.mp fun h01 ↦ hy (by rw [eq_vec2 y, vec2_inj]; exact h01)
  have hz01 : z 0 ≠ 0 ∨ z 1 ≠ 1 :=
    not_and_or.mp fun h01 ↦ hz (by rw [eq_vec2 z, vec2_inj]; exact h01)
  have h0 : a = y 0 + z 0 := by simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hsum
  have h1 : b = y 1 + z 1 := by simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hsum
  have hy_iff : y = 0 ↔ y 0 = 0 ∧ y 1 = 0 := by rw [eq_vec2 y]; simp
  have hz_iff : z = 0 ↔ z 0 = 0 ∧ z 1 = 0 := by rw [eq_vec2 z]; simp
  rw [hy_iff, hz_iff]
  omega

/-- The proper two-dimensional generalized numerical semigroup
`deltaOrdinary ⊤ degLex (vec2 0 1)` satisfies the Generalized Wilf inequality with equality
`2 * 2 ≤ 1 * 4`. -/
theorem satisfiesGeneralizedWilf_deltaOrdinary_top_degLex_vec2_zero_one :
    SatisfiesGeneralizedWilf
      (deltaOrdinary ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 0 1)) := by
  let m := MonomialOrder.degLex (σ := Fin 2)
  let S := deltaOrdinary ⊤ m (vec2 0 1)
  have hf0 : vec2 0 1 ≠ 0 := by simp
  have hfin : HasFiniteInitialSegments ⊤ m := hasFiniteInitialSegments_degLex ⊤
  have hS : IsConeSemigroup ⊤ S := isConeSemigroup_deltaOrdinary hfin trivial
  have hγ : gapDominatedCount S = 2 := by
    rw [gapDominatedCount_deltaOrdinary_top hfin hf0, frobeniusRank_top_degLex_vec2 0 1]
  have hν : gapDominatedSemigroupCount S = 1 :=
    gapDominatedSemigroupCount_deltaOrdinary_top hf0
  let G : Finset (Fin 2 →₀ ℕ) := {vec2 1 0, vec2 1 1, vec2 0 2, vec2 0 3}
  have hGsub : (G : Set (Fin 2 →₀ ℕ)) ⊆ msg S := by
    intro x hx
    simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_msg_deltaOrdinary_top_degLex_vec2_zero_one (Or.inl ⟨rfl, rfl⟩)
    · exact mem_msg_deltaOrdinary_top_degLex_vec2_zero_one (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact mem_msg_deltaOrdinary_top_degLex_vec2_zero_one (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact mem_msg_deltaOrdinary_top_degLex_vec2_zero_one (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hGcard : G.card = 4 := by
    dsimp [G]
    rw [Finset.card_insert_of_notMem (by simp [vec2_inj]),
      Finset.card_insert_of_notMem (by simp [vec2_inj]),
      Finset.card_insert_of_notMem (by simp [vec2_inj]),
      Finset.card_singleton]
  have hmsg_fin : (msg S).Finite := fg_iff_finite_msg.mp (hS.fg IsAffineIntegerCone.fg)
  have he : 4 ≤ embeddingDim S := by
    rw [embeddingDim_def, ← hGcard, ← Set.ncard_coe_finset G]
    exact Set.ncard_le_ncard hGsub hmsg_fin
  rw [satisfiesGeneralizedWilf_def, hγ, hν, one_mul]
  exact he

/-- The proper two-dimensional generalized numerical semigroup
`deltaOrdinary ⊤ degLex (vec2 0 1)` satisfies the Extended Wilf condition relative to `⊤` for
every monomial order `m` with finite initial segments. -/
theorem satisfiesExtendedWilf_deltaOrdinary_top_degLex_vec2_zero_one
    (m : MonomialOrder (Fin 2)) (hfin : HasFiniteInitialSegments ⊤ m) :
    SatisfiesExtendedWilf ⊤
      (deltaOrdinary ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 0 1)) m :=
  satisfiesGeneralizedWilf_deltaOrdinary_top_degLex_vec2_zero_one.satisfiesExtendedWilf
    (by decide) m hfin (isConeSemigroup_deltaOrdinary (hasFiniteInitialSegments_degLex ⊤) trivial)

end ImplicationAndBaseCases

end ConeSemigroup
