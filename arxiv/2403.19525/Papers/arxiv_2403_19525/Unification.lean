module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Konstantinos
   Papafilippou, "Projectivity meets Uniform Post-Interpolant: Classical and Intuitionistic
   Logic", arXiv:2403.19525, https://arxiv.org/abs/2403.19525. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19525.Prerequisites.Logic.Intuitionistic.BoundedBisimulation
public import Papers.arxiv_2403_19525.Defs

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Class-Level Extendability and Downward Closure for Intuitionistic Unification

Formalization of the Kripke-semantic machinery for the unification type of parametric extensions of
intuitionistic propositional logic (Section 5 of `arXiv:2403.19525`):

- Parameter-equivalence `IsParEquiv` between finite rooted Kripke posets over `Var ⊕ Par`,
  together with bridges to `RootedKripkePoset.IsVariantOn (parAtomSet Var Par)` and
  `kripkeSubst`.
- Class-level `B`-extendability (`IsClassBExtendable`), `Γ`-extendability
  (`IsClassGammaExtendable`), and `⊤`-extendability (`IsClassExtendable`) on classes of finite
  rooted Kripke posets, using Aczel cone sums `RootedKripkePoset.coneSum`.
- Semantic equivalence between class-level `B`-extendability of a formula's model class
  `{K | K.Valid A}` and formula-level `B`-extendability (proved via an explicit p-morphism
  unfolding of any finite rooted Kripke poset into the Aczel cone sum of its proper generated
  submodels), together with stability and `E`-extendability of the substitution-pullback image
  class `{kripkeSubst θ N | N.Valid E}`.
- Depth-bounded preservation (`valid_of_boundedSubBisim_of_impDepth_le`,
  `valid_iff_of_boundedBisim_of_impDepth_le`) and Ghilardi's downward-closed model-class
  characterization (`exists_impDepth_le_and_mod_eq_iff_par`,
  `exists_impDepth_zero_and_mod_eq_iff_par`) on `Var ⊕ Par`.
- Preservation of stability and `E`-extendability (and `Γ`-extendability for finite `Γ`) under
  depth-`n` downward closure `RootedKripkePoset.downwardClosure n 𝒦`
  (`isClassBExtendable_downwardClosure`, `isClassGammaExtendable_downwardClosure`).

## Main declarations

- `IsParEquiv`, `isParEquiv_def`, `isParEquiv_iff`,
  `IsParEquiv.refl`, `IsParEquiv.symm`, `IsParEquiv.trans`,
  `IsParEquiv.valid_iff_of_isParametric`, `isParEquiv_of_isVariantOn_parAtomSet`,
  `kripkeSubst_isParEquiv`: parameter-equivalence of finite rooted Kripke posets.
- `IsClassBExtendable`, `isClassBExtendable_def`, `isClassBExtendable_iff`,
  `IsClassBExtendable.valid`, `IsClassBExtendable.extend`, `IsClassGammaExtendable`,
  `isClassGammaExtendable_def`, `isClassGammaExtendable_iff`, `IsClassExtendable`,
  `isClassExtendable_def`, `isClassExtendable_iff`: class-level extendability notions.
- `isClassBExtendable_modelClass_iff_sem`, `isClassBExtendable_modelClass_iff`: characterization
  of `B`-extendability for the model class `{K | K.Valid A}` of a formula `A`.
- `kripkeSubstImageValid`, `kripkeSubstImageValid_def`, `mem_kripkeSubstImageValid_iff`,
  `isStable_kripkeSubstImageValid`, `isClassBExtendable_kripkeSubstImageValid`: stability and
  `E`-extendability of the pullback image class `{kripkeSubst θ N | N.Valid E}`.
- `valid_of_boundedSubBisim_of_impDepth_le`, `valid_iff_of_boundedBisim_of_impDepth_le`,
  `exists_impDepth_le_and_mod_eq_iff_par`, `exists_impDepth_zero_and_mod_eq_iff_par`:
  depth-bounded preservation and Ghilardi's model-class characterization on `Var ⊕ Par`.
- `isClassBExtendable_downwardClosure`, `isClassGammaExtendable_downwardClosure`: preservation of
  stability, `E`-extendability, and `Γ`-extendability under `downwardClosure n`.

## Source correspondence

- `aiml.tex` (`arXiv:2403.19525v2`, Section 5 `aiml.tex:2190–2462`):
  - `par`-equivalence (`aiml.tex:2214–2216`): `IsParEquiv`, `isParEquiv_iff`,
    `isParEquiv_of_isVariantOn_parAtomSet`.
  - Definition 2 (`aiml.tex:2222–2239`): `IsClassBExtendable`,
    `IsClassGammaExtendable`, `IsClassExtendable`, `isClassBExtendable_modelClass_iff`.
  - Lemma 8 (`aiml.tex:2263–2269`): `valid_of_boundedSubBisim_of_impDepth_le`,
    `valid_iff_of_boundedBisim_of_impDepth_le`.
  - Lemma 9 (`aiml.tex:2283–2307`):
    `isClassBExtendable_downwardClosure`.
  - Corollary 3 (`aiml.tex:2309–2316`):
    `isClassGammaExtendable_downwardClosure`.
  - Lemma 10 (`aiml.tex:2318–2324`):
    `exists_impDepth_le_and_mod_eq_iff_par` (for `1 ≤ n`),
    `exists_impDepth_zero_and_mod_eq_iff_par` (for `n = 0`).
-/

public section

universe u v w z

namespace Papers.arxiv_2403_19525

open IntFormula

/-! ### Parameter-Equivalence of Finite Rooted Kripke Posets -/

section ParEquivalence
variable {Var Par : Type u}

/-- Two finite rooted Kripke posets `K₁` and `K₂` over `Var ⊕ Par` are `par`-equivalent
($K_1 \equiv^{\mathrm{par}} K_2$) if there is an order isomorphism between their frames preserving
the atomic valuation of every parameter `p : Par`. -/
@[expose] def IsParEquiv (K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par))
    (K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)) : Prop :=
  K₁.IsEquivOn (parAtomSet Var Par) K₂

/-- Definitional unfolding of `IsParEquiv`. -/
lemma isParEquiv_def (K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par))
    (K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)) :
    IsParEquiv K₁ K₂ = K₁.IsEquivOn (parAtomSet Var Par) K₂ := rfl

/-- Characterization of `IsParEquiv` via an order isomorphism preserving parameter valuations. -/
@[grind =] theorem isParEquiv_iff {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)} :
    IsParEquiv K₁ K₂ ↔
      ∃ e : K₁.World ≃o K₂.World,
        ∀ (w : K₁.World) (p : Par), w ∈ K₁.val (.inr p) ↔ e w ∈ K₂.val (.inr p) := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, fun w p ↦ he w (.inr p) (inr_mem_parAtomSet p)⟩, fun ⟨e, he⟩ ↦
    ⟨e, fun w a ha ↦ ?_⟩⟩
  rcases ha with ⟨p, rfl⟩
  exact he w p

/-- Reflexivity of `IsParEquiv`. -/
theorem IsParEquiv.refl (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) : IsParEquiv K K :=
  RootedKripkePoset.IsEquivOn.refl (parAtomSet Var Par) K

/-- Symmetry of `IsParEquiv`. -/
theorem IsParEquiv.symm {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)} (h : IsParEquiv K₁ K₂) : IsParEquiv K₂ K₁ :=
  RootedKripkePoset.IsEquivOn.symm h

/-- Transitivity of `IsParEquiv`. -/
theorem IsParEquiv.trans {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)} {K₃ : RootedKripkePoset.{u, z} (Var ⊕ Par)}
    (h₁₂ : IsParEquiv K₁ K₂) (h₂₃ : IsParEquiv K₂ K₃) : IsParEquiv K₁ K₃ :=
  RootedKripkePoset.IsEquivOn.trans h₁₂ h₂₃

/-- `par`-equivalent finite rooted Kripke posets validate the exact same parametric formulas
`E ∈ ℒ(par)`. -/
theorem IsParEquiv.valid_iff_of_isParametric {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)} (h : IsParEquiv K₁ K₂)
    {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) : K₁.Valid E ↔ K₂.Valid E :=
  valid_iff_of_isEquivOn_parAtomSet h hE

/-- Every `par`-variant relation `K₁.IsVariantOn (parAtomSet Var Par) K₂` implies
`IsParEquiv K₁ K₂`. -/
theorem isParEquiv_of_isVariantOn_parAtomSet {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (h : K₁.IsVariantOn (parAtomSet Var Par) K₂) : IsParEquiv K₁ K₂ :=
  h.isEquivOn

/-- Every Kripke pullback `kripkeSubst θ K` is `par`-equivalent to `K`. -/
theorem kripkeSubst_isParEquiv (θ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) : IsParEquiv (kripkeSubst θ K) K :=
  kripkeSubst_isEquivOn_parAtomSet θ K

end ParEquivalence

/-! ### Class-Level `B`-Extendability and `Γ`-Extendability -/

section ClassExtendability
variable {Var Par : Type u}

/-- Class-level `B`-extendability of a class `𝒦` of finite rooted Kripke posets: every model in `𝒦`
validates `B`, and for every finite (possibly empty) family `M` of models in `𝒦` and every variant
`K` of `RootedKripkePoset.coneSum M` validating `B`, there exists a `par`-variant `K' ∈ 𝒦` of
`K`. -/
@[expose] def IsClassBExtendable (B : IntFormula (Var ⊕ Par))
    (𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))) : Prop :=
  (∀ K ∈ 𝒦, K.Valid B) ∧
    ∀ {ι : Type v} [Finite ι] (M : ι → RootedKripkePoset.{u, v} (Var ⊕ Par)),
      (∀ i, M i ∈ 𝒦) →
      ∀ K : RootedKripkePoset.{u, v} (Var ⊕ Par),
        K.IsVariant (RootedKripkePoset.coneSum M) →
        K.Valid B →
        ∃ K' ∈ 𝒦, K'.IsVariantOn (parAtomSet Var Par) K

/-- Definitional unfolding of `IsClassBExtendable`. -/
lemma isClassBExtendable_def (B : IntFormula (Var ⊕ Par))
    (𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))) :
    IsClassBExtendable B 𝒦 =
      ((∀ K ∈ 𝒦, K.Valid B) ∧
        ∀ {ι : Type v} [Finite ι] (M : ι → RootedKripkePoset.{u, v} (Var ⊕ Par)),
          (∀ i, M i ∈ 𝒦) →
          ∀ K : RootedKripkePoset.{u, v} (Var ⊕ Par),
            K.IsVariant (RootedKripkePoset.coneSum M) →
            K.Valid B →
            ∃ K' ∈ 𝒦, K'.IsVariantOn (parAtomSet Var Par) K) := rfl

/-- Characterization of `IsClassBExtendable`. -/
@[grind =] theorem isClassBExtendable_iff {B : IntFormula (Var ⊕ Par)}
    {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))} :
    IsClassBExtendable B 𝒦 ↔
      (∀ K ∈ 𝒦, K.Valid B) ∧
        ∀ {ι : Type v} [Finite ι] (M : ι → RootedKripkePoset.{u, v} (Var ⊕ Par)),
          (∀ i, M i ∈ 𝒦) →
          ∀ K : RootedKripkePoset.{u, v} (Var ⊕ Par),
            K.IsVariant (RootedKripkePoset.coneSum M) →
            K.Valid B →
            ∃ K' ∈ 𝒦, K'.IsVariantOn (parAtomSet Var Par) K := Iff.rfl

/-- Every model in a `B`-extendable class validates `B`. -/
theorem IsClassBExtendable.valid {B : IntFormula (Var ⊕ Par)}
    {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))} (h : IsClassBExtendable B 𝒦)
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} (hK : K ∈ 𝒦) : K.Valid B :=
  h.1 K hK

/-- Extension step of `IsClassBExtendable`: any variant `K` of `coneSum M` validating `B` admits a
`par`-variant inside `𝒦`. -/
theorem IsClassBExtendable.extend {B : IntFormula (Var ⊕ Par)}
    {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))} (h : IsClassBExtendable B 𝒦)
    {ι : Type v} [Finite ι] {M : ι → RootedKripkePoset.{u, v} (Var ⊕ Par)}
    (hM : ∀ i, M i ∈ 𝒦) {K : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    (hvar : K.IsVariant (RootedKripkePoset.coneSum M)) (hB : K.Valid B) :
    ∃ K' ∈ 𝒦, K'.IsVariantOn (parAtomSet Var Par) K :=
  h.2 M hM K hvar hB

/-- Class-level `Γ`-extendability: `𝒦` is `B`-extendable for some parametric formula
`B ∈ parSubset Γ`. -/
@[expose] def IsClassGammaExtendable (Γ : Set (IntFormula (Var ⊕ Par)))
    (𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))) : Prop :=
  ∃ B ∈ parSubset Γ, IsClassBExtendable B 𝒦

/-- Definitional unfolding of `IsClassGammaExtendable`. -/
lemma isClassGammaExtendable_def (Γ : Set (IntFormula (Var ⊕ Par)))
    (𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))) :
    IsClassGammaExtendable Γ 𝒦 = ∃ B ∈ parSubset Γ, IsClassBExtendable B 𝒦 := rfl

/-- Characterization of `IsClassGammaExtendable`. -/
@[grind =] theorem isClassGammaExtendable_iff {Γ : Set (IntFormula (Var ⊕ Par))}
    {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))} :
    IsClassGammaExtendable Γ 𝒦 ↔ ∃ B ∈ parSubset Γ, IsClassBExtendable B 𝒦 := Iff.rfl

/-- Unconditional class-level extendability (`⊤`-extendability). -/
@[expose] def IsClassExtendable (𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))) : Prop :=
  IsClassBExtendable .top 𝒦

/-- Definitional unfolding of `IsClassExtendable`. -/
lemma isClassExtendable_def (𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))) :
    IsClassExtendable 𝒦 = IsClassBExtendable .top 𝒦 := rfl

/-- Characterization of `IsClassExtendable` as `⊤`-extendability. -/
@[grind =] theorem isClassExtendable_iff {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))} :
    IsClassExtendable 𝒦 ↔ IsClassBExtendable .top 𝒦 := Iff.rfl

/-- Unfolding pseudo-epimorphism from the Aczel cone sum of all proper generated submodels of `K`
onto `K`. -/
private def coneUnfoldPseudoEpi (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) :
    PseudoEpimorphism
      (Order.AczelCone (fun w : {w : K.World // w ≠ K.root} ↦ (K.generated w.1).World))
      K.World where
  toOrderHom :=
    { toFun := fun x ↦ match x with
        | ⊥ => K.root
        | (⟨_, u⟩ : Σ w : {w : K.World // w ≠ K.root}, (K.generated w.1).World) => u.1
      monotone' := fun a b hab ↦ by
        induction a using WithBot.recBotCoe with
        | bot => exact K.root_le _
        | coe a =>
          rcases a with ⟨w, u⟩
          induction b using WithBot.recBotCoe with
          | bot => exact (WithBot.not_coe_le_bot _ hab).elim
          | coe b =>
            rcases b with ⟨w', u'⟩
            rcases Order.AczelCone.inl_le_inl_iff_exists.mp hab with ⟨rfl, hu⟩
            exact hu }
  exists_map_eq_of_map_le' := fun a b' hab ↦ by
    induction a using WithBot.recBotCoe with
    | bot =>
      by_cases hb : b' = K.root
      · exact ⟨⊥, le_rfl, hb.symm⟩
      · refine ⟨Order.AczelCone.inl (W := fun w : {w : K.World // w ≠ K.root} ↦
          (K.generated w.1).World) ⟨b', hb⟩ ⟨b', le_rfl⟩, Order.AczelCone.root_le _, rfl⟩
    | coe a =>
      rcases a with ⟨w, u⟩
      refine ⟨Order.AczelCone.inl (W := fun w : {w : K.World // w ≠ K.root} ↦
        (K.generated w.1).World) w ⟨b', u.2.trans hab⟩,
        Order.AczelCone.inl_le_inl_iff.mpr hab, rfl⟩

/-- Semantic characterization of class-level `B`-extendability for the model class `{K | K.Valid A}`
of a formula `A` at arbitrary universe level `v`. -/
theorem isClassBExtendable_modelClass_iff_sem (A B : IntFormula (Var ⊕ Par)) :
    IsClassBExtendable B {K : RootedKripkePoset.{u, v} (Var ⊕ Par) | K.Valid A} ↔
      (∀ K : RootedKripkePoset.{u, v} (Var ⊕ Par), K.Valid A → K.Valid B) ∧
        ∀ K : RootedKripkePoset.{u, v} (Var ⊕ Par),
          K.WeaklyValid A → K.Valid B →
            ∃ K' : RootedKripkePoset.{u, v} (Var ⊕ Par),
              K'.IsVariantOn (parAtomSet Var Par) K ∧ K'.Valid A := by
  refine ⟨fun ⟨hAB, hext⟩ ↦ ⟨hAB, fun K hwk hKB ↦ ?_⟩, fun ⟨hAB, hext⟩ ↦ ⟨hAB, ?_⟩⟩
  · let M : {w : K.World // w ≠ K.root} → RootedKripkePoset.{u, v} (Var ⊕ Par) :=
      fun w ↦ K.generated w.1
    have hM : ∀ i, M i ∈ {N : RootedKripkePoset.{u, v} (Var ⊕ Par) | N.Valid A} := fun i ↦
      (K.valid_generated_iff i.1 A).mpr (hwk i.1 i.2)
    let C := RootedKripkePoset.coneSum M
    let f := coneUnfoldPseudoEpi K
    let S : Set (Var ⊕ Par) := {a | K.root ∈ K.val a}
    have hS : ∀ a ∈ S, ∀ x : C.World, x ≠ C.root → x ∈ C.val a := by
      intro a ha x hx
      induction x using WithBot.recBotCoe with
      | bot => exact (hx rfl).elim
      | coe x =>
        rcases x with ⟨w, u⟩
        exact (K.val a).upper (K.root_le u.1) ha
    let L := C.withRootVal S hS
    have hLval : (fun a ↦ UpperSet.comap (f : Order.AczelCone _ →o K.World) (K.val a)) = L.val := by
      funext a; ext x
      induction x using WithBot.recBotCoe with
      | bot =>
        have h1 : C.root ∈ UpperSet.comap (f : Order.AczelCone _ →o K.World) (K.val a) ↔
            K.root ∈ K.val a := Iff.rfl
        have h2 : L.root ∈ L.val a ↔ a ∈ S :=
          RootedKripkePoset.root_mem_withRootVal_iff C S hS a
        exact h1.trans h2.symm
      | coe x =>
        rcases x with ⟨w, u⟩
        have hne : (Order.AczelCone.inl (W := fun i ↦ (M i).World) w u : C.World) ≠ C.root :=
          Order.AczelCone.inl_ne_root (W := fun i ↦ (M i).World) w u
        have h1 : (Order.AczelCone.inl (W := fun i ↦ (M i).World) w u : C.World) ∈
            UpperSet.comap (f : Order.AczelCone _ →o K.World) (K.val a) ↔ u.1 ∈ K.val a := Iff.rfl
        have h2 : (Order.AczelCone.inl (W := fun i ↦ (M i).World) w u : L.World) ∈ L.val a ↔
            u.1 ∈ K.val a :=
          RootedKripkePoset.mem_withRootVal_iff_of_ne C S hS hne a
        exact h1.trans h2.symm
    have hLvalid : ∀ φ : IntFormula (Var ⊕ Par), L.Valid φ ↔ K.Valid φ := fun φ ↦ by
      rw [RootedKripkePoset.valid_iff_forces_root, RootedKripkePoset.valid_iff_forces_root]
      have hf := IntFormula.forces_comap_iff f K.val C.root φ
      have hf' : IntFormula.Forces L.val C.root φ ↔ IntFormula.Forces K.val (f C.root) φ :=
        hLval ▸ hf
      exact hf'
    have hLvar : L.IsVariant C :=
      (RootedKripkePoset.withRootVal_isVariantOn C (X := ∅) S hS fun _ hp ↦ hp.elim).symm
    obtain ⟨L', hL'A, hL'var⟩ := hext M hM L hLvar ((hLvalid B).mpr hKB)
    obtain ⟨S', hS', hpar', hiso⟩ := hL'var.symm.exists_withRootVal_iso
    have hSK' : ∀ a ∈ S', ∀ w : K.World, w ≠ K.root → w ∈ K.val a := fun a ha w hw ↦ by
      let wi : {w : K.World // w ≠ K.root} := ⟨w, hw⟩
      let wu : (M wi).World := ⟨w, le_rfl⟩
      have hne : (Order.AczelCone.inl (W := fun i ↦ (M i).World) wi wu : C.World) ≠ C.root :=
        Order.AczelCone.inl_ne_root (W := fun i ↦ (M i).World) wi wu
      have hmem : (Order.AczelCone.inl (W := fun i ↦ (M i).World) wi wu : L.World) ∈ L.val a :=
        hS' a ha _ hne
      exact (RootedKripkePoset.mem_withRootVal_iff_of_ne C S hS hne a).mp hmem
    let K' := K.withRootVal S' hSK'
    have hL'val : (fun a ↦ UpperSet.comap (f : Order.AczelCone _ →o K.World) (K'.val a)) =
        (L.withRootVal S' hS').val := by
      funext a; ext x
      induction x using WithBot.recBotCoe with
      | bot =>
        have h1 : C.root ∈ UpperSet.comap (f : Order.AczelCone _ →o K.World) (K'.val a) ↔
            a ∈ S' :=
          RootedKripkePoset.root_mem_withRootVal_iff K S' hSK' a
        have h2 : (L.withRootVal S' hS').root ∈ (L.withRootVal S' hS').val a ↔ a ∈ S' :=
          RootedKripkePoset.root_mem_withRootVal_iff L S' hS' a
        exact h1.trans h2.symm
      | coe x =>
        rcases x with ⟨w, u⟩
        have hneC : (Order.AczelCone.inl (W := fun i ↦ (M i).World) w u : C.World) ≠ C.root :=
          Order.AczelCone.inl_ne_root (W := fun i ↦ (M i).World) w u
        have hneK : u.1 ≠ K.root := K.ne_root_of_le u.2 w.2
        have h1 : (Order.AczelCone.inl (W := fun i ↦ (M i).World) w u : C.World) ∈
            UpperSet.comap (f : Order.AczelCone _ →o K.World) (K'.val a) ↔ u.1 ∈ K.val a :=
          RootedKripkePoset.mem_withRootVal_iff_of_ne K S' hSK' hneK a
        have h2 : (Order.AczelCone.inl (W := fun i ↦ (M i).World) w u :
            (L.withRootVal S' hS').World) ∈ (L.withRootVal S' hS').val a ↔ u.1 ∈ K.val a :=
          (RootedKripkePoset.mem_withRootVal_iff_of_ne L S' hS' hneC a).trans
            (RootedKripkePoset.mem_withRootVal_iff_of_ne C S hS hneC a)
        exact h1.trans h2.symm
    have hK'A : K'.Valid A := by
      have h1 : (L.withRootVal S' hS').Valid A := (hiso.valid_iff A).mpr hL'A
      rw [RootedKripkePoset.valid_iff_forces_root] at h1 ⊢
      have hf := IntFormula.forces_comap_iff f K'.val C.root A
      exact (hL'val ▸ hf).mp h1
    refine ⟨K', ?_, hK'A⟩
    refine (RootedKripkePoset.withRootVal_isVariantOn K S' hSK' fun a ha ↦ ?_).symm
    have hp := hpar' a ha
    rwa [RootedKripkePoset.root_mem_withRootVal_iff] at hp
  · intro ι _ M hM K hvar hKB
    have hwkC : (RootedKripkePoset.coneSum M).WeaklyValid A :=
      (RootedKripkePoset.coneSum_weaklyValid_iff M A).mpr hM
    have hwkK : K.WeaklyValid A := (hvar.weaklyValid_iff A).mpr hwkC
    obtain ⟨K', hK'var, hK'A⟩ := hext K hwkK hKB
    exact ⟨K', hK'A, hK'var⟩

/-- Equivalence between class-level `B`-extendability of the model class `{K | K.Valid A}`
(at universe `v = 0`) and formula-level `B`-extendability (`∅ ⊢_IPC A → B` together with
`par`-variant extension of every model weakly validating `A` and validating `B`). -/
theorem isClassBExtendable_modelClass_iff (A B : IntFormula (Var ⊕ Par)) :
    IsClassBExtendable B {K : RootedKripkePoset.{u, 0} (Var ⊕ Par) | K.Valid A} ↔
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) ∧
        ∀ K : RootedKripkePoset.{u, 0} (Var ⊕ Par),
          K.WeaklyValid A → K.Valid B →
            ∃ K' : RootedKripkePoset.{u, 0} (Var ⊕ Par),
              K'.IsVariantOn (parAtomSet Var Par) K ∧ K'.Valid A := by
  rw [isClassBExtendable_modelClass_iff_sem, IntProvable.imp_iff_forall_rootedKripkePoset_valid]

/-! ### Stability and Extendability of Substitution-Pullback Image Classes -/

/-- Image class `kripkeSubstImageValid θ E := {kripkeSubst θ N | N ⊩ E}` of all finite rooted
Kripke posets validating `E` under the Kripke pullback `kripkeSubst θ`. -/
@[expose] def kripkeSubstImageValid (θ : Var → IntFormula (Var ⊕ Par))
    (E : IntFormula (Var ⊕ Par)) : Set (RootedKripkePoset.{u, v} (Var ⊕ Par)) :=
  {K | ∃ N : RootedKripkePoset.{u, v} (Var ⊕ Par), N.Valid E ∧ K = kripkeSubst θ N}

/-- Definitional unfolding of `kripkeSubstImageValid`. -/
lemma kripkeSubstImageValid_def (θ : Var → IntFormula (Var ⊕ Par))
    (E : IntFormula (Var ⊕ Par)) :
    kripkeSubstImageValid.{u, v} θ E =
      {K | ∃ N : RootedKripkePoset.{u, v} (Var ⊕ Par), N.Valid E ∧ K = kripkeSubst θ N} := rfl

/-- Membership characterization for `kripkeSubstImageValid`. -/
@[simp, grind =] theorem mem_kripkeSubstImageValid_iff {θ : Var → IntFormula (Var ⊕ Par)}
    {E : IntFormula (Var ⊕ Par)} {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} :
    K ∈ kripkeSubstImageValid θ E ↔
      ∃ N : RootedKripkePoset.{u, v} (Var ⊕ Par), N.Valid E ∧ K = kripkeSubst θ N := Iff.rfl

/-- The pullback image class `kripkeSubstImageValid θ E` is stable under generated submodels. -/
theorem isStable_kripkeSubstImageValid (θ : Var → IntFormula (Var ⊕ Par))
    (E : IntFormula (Var ⊕ Par)) :
    RootedKripkePoset.IsStable (kripkeSubstImageValid.{u, v} θ E) := by
  rintro K ⟨N, hNE, rfl⟩ w
  refine ⟨N.generated w, (N.valid_generated_iff w E).mpr (hNE w), ?_⟩
  exact RootedKripkePoset.generated_pullback_eq N (substLift θ) w

/-- Helper: pulling back a non-root Aczel cone summand world `Order.AczelCone.inl i w` along an
order isomorphism `e : K.World ≃o (coneSum M).World` yields a non-root world of `K`. -/
private lemma symm_inl_ne_root {ι : Type v} [Finite ι]
    {M : ι → RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    (e : K.World ≃o (RootedKripkePoset.coneSum M).World) (i : ι) (w : (M i).World) :
    e.symm (Order.AczelCone.inl (W := fun k ↦ (M k).World) i w) ≠ K.root := by
  intro heq
  apply Order.AczelCone.inl_ne_root (W := fun k ↦ (M k).World) i w
  have h1 : Order.AczelCone.inl (W := fun k ↦ (M k).World) i w =
      e (e.symm (Order.AczelCone.inl (W := fun k ↦ (M k).World) i w)) :=
    (e.apply_symm_apply _).symm
  have h2 : e (e.symm (Order.AczelCone.inl (W := fun k ↦ (M k).World) i w)) =
      (RootedKripkePoset.coneSum M).root :=
    (congrArg e heq).trans (RootedKripkePoset.orderIso_map_root e)
  exact h1.trans h2

/-- For any parametric formula `E ∈ ℒ(par)` and parametric substitution `θ`, the pullback image
class `kripkeSubstImageValid θ E` is `E`-extendable. -/
theorem isClassBExtendable_kripkeSubstImageValid (θ : Var → IntFormula (Var ⊕ Par))
    {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    IsClassBExtendable E (kripkeSubstImageValid.{u, v} θ E) := by
  refine ⟨?_, ?_⟩
  · rintro K ⟨N, hNE, rfl⟩
    exact ((kripkeSubst_isParEquiv θ N).valid_iff_of_isParametric hE).mpr hNE
  · intro ι _ M hM K hvar hKE
    choose N hNE hMeq using hM
    have hMfun : M = fun i ↦ kripkeSubst θ (N i) := funext hMeq
    subst hMfun
    rcases hvar with ⟨e, hne, _⟩
    let S : Set (Var ⊕ Par) := {a | a ∈ parAtomSet Var Par ∧ K.root ∈ K.val a}
    have hS : ∀ a ∈ S, ∀ x : (RootedKripkePoset.coneSum N).World,
        x ≠ (RootedKripkePoset.coneSum N).root → x ∈ (RootedKripkePoset.coneSum N).val a := by
      rintro a ⟨⟨p, rfl⟩, hroot⟩ x hx
      induction x using WithBot.recBotCoe with
      | bot => exact (hx rfl).elim
      | coe x =>
        rcases x with ⟨i, w⟩
        let z : (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).World :=
          Order.AczelCone.inl (W := fun j ↦ (N j).World) i w
        have hKne : e.symm z ≠ K.root :=
          symm_inl_ne_root (M := fun j ↦ kripkeSubst θ (N j)) e i w
        have hKmem : e.symm z ∈ K.val (.inr p) :=
          (K.val (.inr p)).upper (K.root_le _) hroot
        have hCMmem : z ∈ (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).val (.inr p) :=
          by simpa only [e.apply_symm_apply] using (hne (e.symm z) hKne (.inr p)).mp hKmem
        exact hCMmem
    let N' := (RootedKripkePoset.coneSum N).withRootVal S hS
    have hparEquiv : IsParEquiv N' K := by
      refine isParEquiv_iff.mpr ⟨e.symm, fun x p ↦ ?_⟩
      induction x using WithBot.recBotCoe with
      | bot =>
        have hrootMap : e.symm (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).root =
            K.root :=
          RootedKripkePoset.orderIso_map_root e.symm
        change N'.root ∈ N'.val (.inr p) ↔
          e.symm (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).root ∈ K.val (.inr p)
        rw [RootedKripkePoset.root_mem_withRootVal_iff, hrootMap]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨inr_mem_parAtomSet p, h⟩⟩
      | coe x =>
        rcases x with ⟨i, w⟩
        let z : (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).World :=
          Order.AczelCone.inl (W := fun j ↦ (N j).World) i w
        have hxne : (z : (RootedKripkePoset.coneSum N).World) ≠
            (RootedKripkePoset.coneSum N).root :=
          Order.AczelCone.inl_ne_root (W := fun j ↦ (N j).World) i w
        have hKne : e.symm z ≠ K.root :=
          symm_inl_ne_root (M := fun j ↦ kripkeSubst θ (N j)) e i w
        have h1 : (z : N'.World) ∈ N'.val (.inr p) ↔ w ∈ (N i).val (.inr p) :=
          RootedKripkePoset.mem_withRootVal_iff_of_ne (RootedKripkePoset.coneSum N) S hS hxne
            (.inr p)
        have h2 : z ∈ (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).val (.inr p) ↔
            e.symm z ∈ K.val (.inr p) := by
          simpa only [e.apply_symm_apply] using (hne (e.symm z) hKne (.inr p)).symm
        exact h1.trans h2
    have hN'E : N'.Valid E := (hparEquiv.valid_iff_of_isParametric hE).mpr hKE
    refine ⟨kripkeSubst θ N', ⟨N', hN'E, rfl⟩, e.symm, ?_, ?_⟩
    · intro x hx a
      induction x using WithBot.recBotCoe with
      | bot => exact (hx rfl).elim
      | coe x =>
        rcases x with ⟨i, w⟩
        let z : (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).World :=
          Order.AczelCone.inl (W := fun j ↦ (N j).World) i w
        have hxne : (z : (RootedKripkePoset.coneSum N).World) ≠
            (RootedKripkePoset.coneSum N).root :=
          Order.AczelCone.inl_ne_root (W := fun j ↦ (N j).World) i w
        have hKne : e.symm z ≠ K.root :=
          symm_inl_ne_root (M := fun j ↦ kripkeSubst θ (N j)) e i w
        have h1 : (z : (kripkeSubst θ N').World) ∈ (kripkeSubst θ N').val a ↔
            (RootedKripkePoset.coneSum N).Forces z (substLift θ a) :=
          RootedKripkePoset.forces_withRootVal_iff_of_ne (RootedKripkePoset.coneSum N) S hS hxne
            (substLift θ a)
        have h2 : (RootedKripkePoset.coneSum N).Forces z (substLift θ a) ↔
            (N i).Forces w (substLift θ a) :=
          RootedKripkePoset.forces_coneSum_inl_iff N i w (substLift θ a)
        have h3 : z ∈ (RootedKripkePoset.coneSum (fun j ↦ kripkeSubst θ (N j))).val a ↔
            e.symm z ∈ K.val a := by
          simpa only [e.apply_symm_apply] using (hne (e.symm z) hKne a).symm
        exact h1.trans (h2.trans h3)
    · rintro a ⟨p, rfl⟩
      have h1 : (kripkeSubst θ N').root ∈ (kripkeSubst θ N').val (.inr p) ↔
          N'.root ∈ N'.val (.inr p) := Iff.rfl
      rw [h1, RootedKripkePoset.root_mem_withRootVal_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨inr_mem_parAtomSet p, h⟩⟩

end ClassExtendability

/-! ### Depth-Bounded Preservation and Ghilardi's Model-Class Characterization on `Var ⊕ Par` -/

section BoundedBisimReexports
variable {Var Par : Type u}

/-- Depth-bounded preservation along bounded sub-bisimulation on `Var ⊕ Par`: if `K ≤_n K'` and
`A.impDepth ≤ n`, then validity of `A` in `K'` implies validity of `A` in `K`. -/
theorem valid_of_boundedSubBisim_of_impDepth_le {n : ℕ}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K' : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (h : K.BoundedSubBisim n K') {A : IntFormula (Var ⊕ Par)} (hd : A.impDepth ≤ n)
    (hvalid : K'.Valid A) : K.Valid A :=
  h.valid_of_impDepth_le hd hvalid

/-- Depth-bounded invariance along bounded bisimulation on `Var ⊕ Par`: if `K ⇌_n K'` and
`A.impDepth ≤ n`, then `K` and `K'` validate `A` equivalently. -/
theorem valid_iff_of_boundedBisim_of_impDepth_le {n : ℕ}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K' : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (h : K.BoundedBisim n K') {A : IntFormula (Var ⊕ Par)} (hd : A.impDepth ≤ n) :
    K.Valid A ↔ K'.Valid A :=
  h.valid_iff_of_impDepth_le hd

/-- **Ghilardi's Model-Class Characterization on `Var ⊕ Par`** (for `1 ≤ n`): over a finite atom
type `Var ⊕ Par`, a class `𝒦` of finite rooted Kripke posets equals `{K | K.Valid A}` for some
formula `A` with `A.impDepth ≤ n` iff `𝒦` is `≤_n`-downward closed. -/
theorem exists_impDepth_le_and_mod_eq_iff_par [Finite (Var ⊕ Par)] {n : ℕ} (hn : 1 ≤ n)
    {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))} :
    (∃ A : IntFormula (Var ⊕ Par), A.impDepth ≤ n ∧ 𝒦 = {K | K.Valid A}) ↔
      RootedKripkePoset.IsDownwardClosed n 𝒦 :=
  RootedKripkePoset.exists_impDepth_le_and_mod_eq_iff hn

/-- Exact depth-`0` model-class characterization on `Var ⊕ Par`: over a finite atom type
`Var ⊕ Par`, a class `𝒦` equals `{K | K.Valid A}` for some formula `A` with `A.impDepth ≤ 0` iff
`𝒦` is `≤_0`-downward closed and proper (`𝒦 ≠ Set.univ`). -/
theorem exists_impDepth_zero_and_mod_eq_iff_par [Finite (Var ⊕ Par)]
    {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))} :
    (∃ A : IntFormula (Var ⊕ Par), A.impDepth ≤ 0 ∧ 𝒦 = {K | K.Valid A}) ↔
      RootedKripkePoset.IsDownwardClosed 0 𝒦 ∧ 𝒦 ≠ Set.univ :=
  RootedKripkePoset.exists_impDepth_zero_and_mod_eq_iff

end BoundedBisimReexports

/-! ### Preservation of Stability and Extendability under Downward Closure -/

section DownwardClosureExtendability
variable {Var Par : Type u}

/-- If `e : K₁.World ≃o K₂.World` preserves valuations at every non-root world, then for every
non-root world `w ≠ K₁.root` the generated submodels `K₁.generated w` and `K₂.generated (e w)` are
Kripke-isomorphic. -/
private lemma generated_kripkeIso_of_variant_orderIso
    {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (e : K₁.World ≃o K₂.World)
    (hne : ∀ w : K₁.World, w ≠ K₁.root → ∀ a : Var ⊕ Par, w ∈ K₁.val a ↔ e w ∈ K₂.val a)
    {w : K₁.World} (hw : w ≠ K₁.root) :
    (K₁.generated w).KripkeIso (K₂.generated (e w)) := by
  rw [RootedKripkePoset.kripkeIso_iff]
  let e' : Set.Ici w ≃o Set.Ici (e w) :=
    { toFun := fun u ↦ ⟨e u.1, e.monotone u.2⟩
      invFun := fun u' ↦ ⟨e.symm u'.1, by
        have h : e.symm (e w) ≤ e.symm u'.1 := e.symm.monotone u'.2
        rwa [e.symm_apply_apply] at h⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun u' ↦ Subtype.ext (e.apply_symm_apply u'.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  exact ⟨e', fun u a ↦ hne u.1 (K₁.ne_root_of_le u.2 hw) a⟩

/-- Inductive depth-`d` bisimulation between variants `K` of `coneSum M` and `K'` of `coneSum M'`
sharing the same root valuation, whenever every generated submodel `(M i).generated w` is
`m`-bisimilar to some `M' j` and every `M' j` is `m`-bisimilar to some `(M i).generated w`. -/
private lemma coneSum_variant_boundedBisim {ι ι' : Type v} [Finite ι] [Finite ι']
    {M : ι → RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {M' : ι' → RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K K' : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    (hK : K.IsVariant (RootedKripkePoset.coneSum M))
    (hK' : K'.IsVariant (RootedKripkePoset.coneSum M'))
    (hroot : ∀ a : Var ⊕ Par, K.root ∈ K.val a ↔ K'.root ∈ K'.val a)
    {m : ℕ}
    (hforth : ∀ (i : ι) (w : (M i).World), ∃ j : ι', ((M i).generated w).BoundedBisim m (M' j))
    (hback : ∀ j : ι', ∃ (i : ι) (w : (M i).World), ((M i).generated w).BoundedBisim m (M' j)) :
    ∀ d : ℕ, d ≤ m → K.BoundedBisim d K' := by
  rcases hK with ⟨e, hne, _⟩
  rcases hK' with ⟨e', hne', _⟩
  intro d hd
  induction d with
  | zero => exact hroot
  | succ d ih =>
    have hdm : d ≤ m := Nat.le_of_succ_le hd
    refine ⟨fun x ↦ ?_, fun x' ↦ ?_⟩
    · by_cases hx : x = K.root
      · subst hx
        refine ⟨K'.root, ?_⟩
        exact (RootedKripkePoset.BoundedBisim.of_kripkeIso d
          (RootedKripkePoset.generated_root_kripkeIso K)).trans
          ((ih hdm).trans (RootedKripkePoset.BoundedBisim.of_kripkeIso d
            (RootedKripkePoset.generated_root_kripkeIso K').symm))
      · have hex : e x ≠ (RootedKripkePoset.coneSum M).root := fun heq ↦
          hx (e.injective (heq.trans (RootedKripkePoset.orderIso_map_root e).symm))
        cases hval : e x using WithBot.recBotCoe with
        | bot => exact (hex hval).elim
        | coe iw =>
          rcases iw with ⟨i, w⟩
          obtain ⟨j, hjb⟩ := hforth i w
          let y' : (RootedKripkePoset.coneSum M').World :=
            Order.AczelCone.inl (W := fun k ↦ (M' k).World) j (M' j).root
          have hy' : e'.symm y' ≠ K'.root := symm_inl_ne_root e' j (M' j).root
          refine ⟨e'.symm y', ?_⟩
          have h1 : (K.generated x).BoundedBisim d ((M i).generated w) :=
            RootedKripkePoset.BoundedBisim.of_kripkeIso d
              ((generated_kripkeIso_of_variant_orderIso e hne hx).trans
                (hval ▸ RootedKripkePoset.generated_coneSum_inl_kripkeIso M i w))
          have h2 : ((M i).generated w).BoundedBisim d (M' j) := hjb.of_le hdm
          have h3 : (M' j).BoundedBisim d (K'.generated (e'.symm y')) := by
            have hiso1 : (M' j).KripkeIso ((M' j).generated (M' j).root) :=
              (RootedKripkePoset.generated_root_kripkeIso (M' j)).symm
            have hiso2 : ((M' j).generated (M' j).root).KripkeIso
                ((RootedKripkePoset.coneSum M').generated y') :=
              (RootedKripkePoset.generated_coneSum_inl_kripkeIso M' j (M' j).root).symm
            have hiso3 : ((RootedKripkePoset.coneSum M').generated y').KripkeIso
                (K'.generated (e'.symm y')) := by
              have htmp := (generated_kripkeIso_of_variant_orderIso e' hne' hy').symm
              simpa only [e'.apply_symm_apply] using htmp
            exact RootedKripkePoset.BoundedBisim.of_kripkeIso d (hiso1.trans (hiso2.trans hiso3))
          exact h1.trans (h2.trans h3)
    · by_cases hx' : x' = K'.root
      · subst hx'
        refine ⟨K.root, ?_⟩
        exact (RootedKripkePoset.BoundedBisim.of_kripkeIso d
          (RootedKripkePoset.generated_root_kripkeIso K)).trans
          ((ih hdm).trans (RootedKripkePoset.BoundedBisim.of_kripkeIso d
            (RootedKripkePoset.generated_root_kripkeIso K').symm))
      · have hex' : e' x' ≠ (RootedKripkePoset.coneSum M').root := fun heq ↦
          hx' (e'.injective (heq.trans (RootedKripkePoset.orderIso_map_root e').symm))
        cases hval' : e' x' using WithBot.recBotCoe with
        | bot => exact (hex' hval').elim
        | coe ju' =>
          rcases ju' with ⟨j, u'⟩
          obtain ⟨i, w, hjb⟩ := hback j
          have hsucc : ((M i).generated w).BoundedBisim (d + 1) (M' j) := hjb.of_le hd
          obtain ⟨v, hv⟩ := hsucc.2 u'
          let y : (RootedKripkePoset.coneSum M).World :=
            Order.AczelCone.inl (W := fun k ↦ (M k).World) i v.1
          have hy : e.symm y ≠ K.root := symm_inl_ne_root e i v.1
          refine ⟨e.symm y, ?_⟩
          have h1 : (K.generated (e.symm y)).BoundedBisim d (((M i).generated w).generated v) := by
            have hiso1 : (K.generated (e.symm y)).KripkeIso
                ((RootedKripkePoset.coneSum M).generated y) := by
              have htmp := generated_kripkeIso_of_variant_orderIso e hne hy
              simpa only [e.apply_symm_apply] using htmp
            have hiso2 : ((RootedKripkePoset.coneSum M).generated y).KripkeIso
                ((M i).generated v.1) :=
              RootedKripkePoset.generated_coneSum_inl_kripkeIso M i v.1
            have hiso3 : ((M i).generated v.1).KripkeIso (((M i).generated w).generated v) :=
              (RootedKripkePoset.generated_generated_kripkeIso (M i) w v).symm
            exact RootedKripkePoset.BoundedBisim.of_kripkeIso d (hiso1.trans (hiso2.trans hiso3))
          have h3 : ((M' j).generated u').BoundedBisim d (K'.generated x') :=
            RootedKripkePoset.BoundedBisim.of_kripkeIso d
              (((generated_kripkeIso_of_variant_orderIso e' hne' hx').trans
                (hval' ▸ RootedKripkePoset.generated_coneSum_inl_kripkeIso M' j u')).symm)
          exact h1.trans (hv.trans h3)

/-- **Preservation of Stability and `E`-Extendability under Downward Closure**: if `𝒦` is a stable
`E`-extendable class of finite rooted Kripke posets and `E.impDepth < n`, then
`RootedKripkePoset.downwardClosure n 𝒦` is also stable and `E`-extendable. -/
theorem isClassBExtendable_downwardClosure {E : IntFormula (Var ⊕ Par)}
    {𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))}
    (hstable : RootedKripkePoset.IsStable 𝒦) (hext : IsClassBExtendable E 𝒦)
    {n : ℕ} (hn : E.impDepth < n) :
    RootedKripkePoset.IsStable (RootedKripkePoset.downwardClosure n 𝒦) ∧
      IsClassBExtendable E (RootedKripkePoset.downwardClosure n 𝒦) := by
  refine ⟨RootedKripkePoset.isStable_downwardClosure n 𝒦, ?_, ?_⟩
  · rintro K ⟨K', hK', hsub⟩
    exact hsub.valid_of_impDepth_le (Nat.le_of_lt hn) (hext.valid hK')
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hn))
    have hEm : E.impDepth ≤ m := Nat.le_of_lt_succ hn
    intro ι _ M hM K hvar hKE
    have hrep : ∀ iw : Σ i : ι, (M i).World,
        ∃ N' ∈ 𝒦, ((M iw.1).generated iw.2).BoundedBisim m N' := by
      rintro ⟨i, w⟩
      obtain ⟨N, hN, hsub⟩ := hM i
      obtain ⟨u, hu⟩ := hsub w
      exact ⟨N.generated u, hstable N hN u, hu⟩
    let ι' : Type v := Σ i : ι, (M i).World
    let M' : ι' → RootedKripkePoset.{u, v} (Var ⊕ Par) := fun iw ↦ Classical.choose (hrep iw)
    have hM'mem : ∀ j : ι', M' j ∈ 𝒦 := fun j ↦ (Classical.choose_spec (hrep j)).1
    have hM'bisim : ∀ (i : ι) (w : (M i).World),
        ((M i).generated w).BoundedBisim m (M' ⟨i, w⟩) := fun i w ↦
      (Classical.choose_spec (hrep ⟨i, w⟩)).2
    have hforth : ∀ (i : ι) (w : (M i).World),
        ∃ j : ι', ((M i).generated w).BoundedBisim m (M' j) :=
      fun i w ↦ ⟨⟨i, w⟩, hM'bisim i w⟩
    have hback : ∀ j : ι',
        ∃ (i : ι) (w : (M i).World), ((M i).generated w).BoundedBisim m (M' j) :=
      fun ⟨i, w⟩ ↦ ⟨i, w, hM'bisim i w⟩
    rcases hvar with ⟨e, hne, _⟩
    have hvar' : K.IsVariant (RootedKripkePoset.coneSum M) := ⟨e, hne, fun _ hp ↦ hp.elim⟩
    let C' := RootedKripkePoset.coneSum M'
    let S : Set (Var ⊕ Par) := {a | K.root ∈ K.val a}
    have hS : ∀ a ∈ S, ∀ x' : C'.World, x' ≠ C'.root → x' ∈ C'.val a := by
      intro a ha x' hx'
      induction x' using WithBot.recBotCoe with
      | bot => exact (hx' rfl).elim
      | coe x' =>
        rcases x' with ⟨⟨i, w⟩, u'⟩
        have h0 : ((M i).generated w).BoundedBisim 0 (M' ⟨i, w⟩) :=
          (hM'bisim i w).of_le (Nat.zero_le m)
        let y : (RootedKripkePoset.coneSum M).World :=
          Order.AczelCone.inl (W := fun k ↦ (M k).World) i w
        have hy : e.symm y ≠ K.root := symm_inl_ne_root e i w
        have hKmem : e.symm y ∈ K.val a := (K.val a).upper (K.root_le _) ha
        have hMw : w ∈ (M i).val a := by
          have := (hne (e.symm y) hy a).mp hKmem
          rwa [e.apply_symm_apply] at this
        have hM'root : (M' ⟨i, w⟩).root ∈ (M' ⟨i, w⟩).val a := (h0 a).mp hMw
        exact ((M' ⟨i, w⟩).val a).upper ((M' ⟨i, w⟩).root_le u') hM'root
    let K' := C'.withRootVal S hS
    have hK'var : K'.IsVariant C' :=
      (RootedKripkePoset.withRootVal_isVariantOn C' (X := ∅) S hS fun _ hp ↦ hp.elim).symm
    have hrootKK' : ∀ a : Var ⊕ Par, K.root ∈ K.val a ↔ K'.root ∈ K'.val a := fun a ↦
      (RootedKripkePoset.root_mem_withRootVal_iff C' S hS a).symm
    have hKK' : K.BoundedBisim m K' :=
      coneSum_variant_boundedBisim hvar' hK'var hrootKK' hforth hback m le_rfl
    have hK'E : K'.Valid E := (hKK'.valid_iff_of_impDepth_le hEm).mp hKE
    obtain ⟨Kbar', hKbar'mem, hKbar'par⟩ := hext.extend hM'mem hK'var hK'E
    have hKbar'varC' : Kbar'.IsVariant C' :=
      (hKbar'par.mono (Set.empty_subset _)).trans hK'var
    rcases hKbar'varC' with ⟨ebar', hnebar', _⟩
    have hKbar'varC'' : Kbar'.IsVariant C' := ⟨ebar', hnebar', fun _ hp ↦ hp.elim⟩
    let Sbar : Set (Var ⊕ Par) := {a | Kbar'.root ∈ Kbar'.val a}
    have hSbar : ∀ a ∈ Sbar, ∀ x : K.World, x ≠ K.root → x ∈ K.val a := by
      intro a ha x hx
      have hex : e x ≠ (RootedKripkePoset.coneSum M).root := fun heq ↦
        hx (e.injective (heq.trans (RootedKripkePoset.orderIso_map_root e).symm))
      cases hval : e x using WithBot.recBotCoe with
      | bot => exact (hex hval).elim
      | coe iw =>
        rcases iw with ⟨i, w⟩
        have h0 : ((M i).generated w).BoundedBisim 0 (M' ⟨i, w⟩) :=
          (hM'bisim i w).of_le (Nat.zero_le m)
        let j0 : ι' := ⟨i, w⟩
        let y' : C'.World :=
          Order.AczelCone.inl (W := fun k ↦ (M' k).World) j0 (M' j0).root
        have hy' : ebar'.symm y' ≠ Kbar'.root := symm_inl_ne_root ebar' j0 (M' j0).root
        have hKbar'mem' : ebar'.symm y' ∈ Kbar'.val a := (Kbar'.val a).upper (Kbar'.root_le _) ha
        have hM'root : (M' j0).root ∈ (M' j0).val a := by
          have := (hnebar' (ebar'.symm y') hy' a).mp hKbar'mem'
          rwa [ebar'.apply_symm_apply] at this
        have hMw : w ∈ (M i).val a := (h0 a).mpr hM'root
        exact (hne x hx a).mpr (by rw [hval]; exact hMw)
    let Kbar := K.withRootVal Sbar hSbar
    have hKbarPar : Kbar.IsVariantOn (parAtomSet Var Par) K := by
      refine (RootedKripkePoset.withRootVal_isVariantOn K Sbar hSbar fun a ha ↦ ?_).symm
      rcases hKbar'par with ⟨_, _, hrootpar⟩
      exact (hrootpar a ha).trans (RootedKripkePoset.root_mem_withRootVal_iff C' S hS a)
    have hKbarVarC : Kbar.IsVariant (RootedKripkePoset.coneSum M) :=
      (hKbarPar.mono (Set.empty_subset _)).trans hvar'
    have hrootBar : ∀ a : Var ⊕ Par, Kbar.root ∈ Kbar.val a ↔ Kbar'.root ∈ Kbar'.val a := fun a ↦
      RootedKripkePoset.root_mem_withRootVal_iff K Sbar hSbar a
    have hKbarBisim : Kbar.BoundedBisim m Kbar' :=
      coneSum_variant_boundedBisim hKbarVarC hKbar'varC'' hrootBar hforth hback m le_rfl
    have hKbarSub : Kbar.BoundedSubBisim (m + 1) Kbar' := by
      intro x
      by_cases hx : (x : K.World) = K.root
      · subst hx
        refine ⟨Kbar'.root, ?_⟩
        exact (RootedKripkePoset.BoundedBisim.of_kripkeIso m
          (RootedKripkePoset.generated_root_kripkeIso Kbar)).trans
          (hKbarBisim.trans (RootedKripkePoset.BoundedBisim.of_kripkeIso m
            (RootedKripkePoset.generated_root_kripkeIso Kbar').symm))
      · have hex : e x ≠ (RootedKripkePoset.coneSum M).root := fun heq ↦
          hx (e.injective (heq.trans (RootedKripkePoset.orderIso_map_root e).symm))
        cases hval : e x using WithBot.recBotCoe with
        | bot => exact (hex hval).elim
        | coe iw =>
          rcases iw with ⟨i, w⟩
          let j0 : ι' := ⟨i, w⟩
          let y' : C'.World :=
            Order.AczelCone.inl (W := fun k ↦ (M' k).World) j0 (M' j0).root
          have hy' : ebar'.symm y' ≠ Kbar'.root := symm_inl_ne_root ebar' j0 (M' j0).root
          refine ⟨ebar'.symm y', ?_⟩
          have hgenEq : Kbar.generated x = K.generated x :=
            RootedKripkePoset.generated_withRootVal_eq_of_ne K Sbar hSbar hx
          have h1 : (Kbar.generated x).BoundedBisim m ((M i).generated w) := by
            rw [hgenEq]
            exact RootedKripkePoset.BoundedBisim.of_kripkeIso m
              ((generated_kripkeIso_of_variant_orderIso e hne hx).trans
                (hval ▸ RootedKripkePoset.generated_coneSum_inl_kripkeIso M i w))
          have h3 : (M' j0).BoundedBisim m (Kbar'.generated (ebar'.symm y')) := by
            have hiso1 : (M' j0).KripkeIso ((M' j0).generated (M' j0).root) :=
              (RootedKripkePoset.generated_root_kripkeIso (M' j0)).symm
            have hiso2 : ((M' j0).generated (M' j0).root).KripkeIso (C'.generated y') :=
              (RootedKripkePoset.generated_coneSum_inl_kripkeIso M' j0 (M' j0).root).symm
            have hiso3 : (C'.generated y').KripkeIso (Kbar'.generated (ebar'.symm y')) := by
              have htmp := (generated_kripkeIso_of_variant_orderIso ebar' hnebar' hy').symm
              simpa only [ebar'.apply_symm_apply] using htmp
            exact RootedKripkePoset.BoundedBisim.of_kripkeIso m (hiso1.trans (hiso2.trans hiso3))
          exact h1.trans ((hM'bisim i w).trans h3)
    exact ⟨Kbar, ⟨Kbar', hKbar'mem, hKbarSub⟩, hKbarPar⟩

/-- **Preservation of Stability and `Γ`-Extendability under Downward Closure**: for any finite
formula set `Γ`, there exists a uniform threshold `m : ℕ` (depending only on `Γ`) such that for
every stable `Γ`-extendable class `𝒦` and every `n > m`, `RootedKripkePoset.downwardClosure n 𝒦`
is also stable and `Γ`-extendable. -/
theorem isClassGammaExtendable_downwardClosure {Γ : Set (IntFormula (Var ⊕ Par))}
    (hΓ : Γ.Finite) :
    ∃ m : ℕ, ∀ (𝒦 : Set (RootedKripkePoset.{u, v} (Var ⊕ Par))),
      RootedKripkePoset.IsStable 𝒦 →
      IsClassGammaExtendable Γ 𝒦 →
      ∀ n : ℕ, m < n →
        RootedKripkePoset.IsStable (RootedKripkePoset.downwardClosure n 𝒦) ∧
          IsClassGammaExtendable Γ (RootedKripkePoset.downwardClosure n 𝒦) := by
  classical
  have hΓpar : (parSubset Γ).Finite := hΓ.subset fun _ h ↦ h.1
  refine ⟨hΓpar.toFinset.sup IntFormula.impDepth, fun 𝒦 hstable ⟨E, hE, hext⟩ n hmn ↦ ?_⟩
  have hEm : E.impDepth ≤ hΓpar.toFinset.sup IntFormula.impDepth :=
    Finset.le_sup (f := IntFormula.impDepth) ((Set.Finite.mem_toFinset hΓpar).mpr hE)
  obtain ⟨hst, hext'⟩ := isClassBExtendable_downwardClosure hstable hext (lt_of_le_of_lt hEm hmn)
  exact ⟨hst, E, hE, hext'⟩

end DownwardClosureExtendability

end Papers.arxiv_2403_19525
