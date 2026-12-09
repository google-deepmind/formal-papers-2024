module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, Tao Gu, David J.
   Pym, "Inferentialist Resource Semantics", arXiv:2402.09217 (v6),
   https://arxiv.org/abs/2402.09217v6, DOI: https://doi.org/10.46298/entics.14727. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Substructural.BunchedLogic.BaseExtension
public import PaperLib.Logic.Substructural.BunchedLogic.Bunch
public import PaperLib.Logic.Intuitionistic.BaseExtension
public import Papers.arxiv_2402_09217.Prerequisites.Logic.LinearLogic.BaseExtension
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Inferentialist Resource Semantics

Formalization of Sections 1 and 3 of Alexander V. Gheorghiu, Tao Gu, and David J. Pym,
*Inferentialist Resource Semantics* (`arXiv:2402.09217v6`,
`mfps.tex`), proved from standard Lean axioms:

1. **General `(Gen-Inf)` Inferentialist Resource Semantics (`ResourceSemantics`)**: contextual
   consequence `ResourceSemantics.GenInf` and global consequence `ResourceSemantics.Entails`,
   instantiated on IPL (`iplResourceSemantics`), IMALL (`imallResourceSemantics`), and BI
   (`biResourceSemantics`), yielding `inferentialist_unification_thesis`.
2. **Vending Machine & Number-of-Uses in IPL and IMALL**: duplication in IPL
   (`ipl_vending_duplicates`) vs linear consumption in IMALL (`imall_vending_one_euro`,
   `imall_vending_two_euros`, `vendingBase_supports_two_euros`, `imall_vending_no_free_choc`),
   atomic cut (`linearBaseDerives_cut`), tensor-of-atoms reduction and simulation rules
   (`tensorAtoms`, `tensorSimRules`, `baseSupports_tensorAtoms_iff_sim`), and `&` / `⊕` laws.
3. **BI Ordered-Monoid Kripke Semantics & Sharing/Separation**: persistent satisfaction
   (`MonoidSatisfies`, `MonoidSatisfies.mono`), the `(ℕ, ≤, +, 0)` vending machine, sharing vs
   separation (`bi_sharing_bunchExt`, `not_mul_leaf_bunchExt_leaf`), process splitting
   (`bi_process_split`), and `→` vs `-*` (`bi_imp_preserves_arg`,
   `not_biDeriv_wand_preserves_arg`).

## Main declarations

- `Papers.arxiv_2402_09217.ResourceSemantics`, `ResourceSemantics.GenInf`,
  `ResourceSemantics.Entails`, `iplResourceSemantics`, `imallResourceSemantics`,
  `biResourceSemantics`, `inferentialist_unification_thesis`
- `Papers.arxiv_2402_09217.ipl_vending_duplicates`, `imall_vending_two_euros`,
  `imall_vending_no_free_choc`, `linearBaseDerives_cut`, `tensorAtoms`, `tensorSimRules`,
  `baseSupports_tensorAtoms_iff_sim`, `baseEntailsIn_plus_singleton_iff`
- `Papers.arxiv_2402_09217.MonoidSatisfies`, `MonoidSatisfies.mono`,
  `bi_monoid_vending_three_shared`, `bi_monoid_vending_three_not_sep`,
  `bi_monoid_vending_five_sep`, `not_mul_leaf_bunchExt_leaf`, `bi_process_split`,
  `bi_imp_preserves_arg`, `not_bi_wand_preserves_arg_baseEntails`

## Source correspondence

- `mfps.tex`: Section 1 (`\label{sec:intro}`, lines 96–155),
  Section 2.2 (`\label{rem:vmm-ll}`, lines 384–391), Section 2.3 (lines 648–650), Section 3
  (`\label{sec:res-int}`, lines 709–775), Section 3.2
  (`\label{subsec:BI}`, lines 778–814), and Section 3.3 (`\label{subsec:thesis}`, lines 815–827).

## Formalization Notes

None.
-/

public section
universe u
namespace Papers.arxiv_2402_09217
open IntFormula LinearLogic PaperLib.BunchedLogic

/-! ### General `(Gen-Inf)` Inferentialist Resource Semantics -/

/-- An inferentialist resource semantics over preordered bases `Base`, policies `Policy`, state
assertions `Formula`, atomic resources `Resource`, and contextual resources `CtxResource`. -/
structure ResourceSemantics (Base Policy Formula Resource CtxResource : Type*)
    [Preorder Base] where
  /-- Combination of a contextual atomic resource with a supplied atomic resource. -/
  fill : CtxResource → Resource → Resource
  /-- Identity contextual resource representing no pre-supplied ambient resource. -/
  idCtx : CtxResource
  /-- Support judgment asserting that base `B` models policy `Γ` with resource `U`. -/
  supportsPolicy : Base → Resource → Policy → Prop
  /-- Support judgment asserting that base `B` satisfies formula `φ` with resource `U`. -/
  supportsFormula : Base → Resource → Formula → Prop

namespace ResourceSemantics
variable {Base Policy Formula Resource CtxResource : Type*} [Preorder Base]
  (S : ResourceSemantics Base Policy Formula Resource CtxResource)

/-- General inferentialist support judgment `S.GenInf B R Γ φ`: in every extension `C ≥ B`, any
resource `U` supporting policy `Γ` combines with contextual resource `R` to support `φ`. -/
def GenInf (B : Base) (R : CtxResource) (Γ : Policy) (φ : Formula) : Prop :=
  ∀ C : Base, B ≤ C → ∀ U : Resource, S.supportsPolicy C U Γ → S.supportsFormula C (S.fill R U) φ
/-- Definitional unfolding of `ResourceSemantics.GenInf`. -/
theorem genInf_def (B : Base) (R : CtxResource) (Γ : Policy) (φ : Formula) :
    S.GenInf B R Γ φ = ∀ C : Base, B ≤ C → ∀ U : Resource,
      S.supportsPolicy C U Γ → S.supportsFormula C (S.fill R U) φ := by rfl
/-- Biconditional characterization of `ResourceSemantics.GenInf`. -/
@[grind =] theorem genInf_iff (B : Base) (R : CtxResource) (Γ : Policy) (φ : Formula) :
    S.GenInf B R Γ φ ↔ ∀ C : Base, B ≤ C → ∀ U : Resource,
      S.supportsPolicy C U Γ → S.supportsFormula C (S.fill R U) φ := Iff.rfl
/-- Global inferentialist entailment `S.Entails Γ φ` in `S.idCtx` across all bases `B`. -/
def Entails (Γ : Policy) (φ : Formula) : Prop := ∀ B : Base, S.GenInf B S.idCtx Γ φ
/-- Definitional unfolding of `ResourceSemantics.Entails`. -/
theorem entails_def (Γ : Policy) (φ : Formula) :
    S.Entails Γ φ = ∀ B : Base, S.GenInf B S.idCtx Γ φ := by rfl
/-- Direct resource-transmission characterization of `ResourceSemantics.Entails`. -/
@[grind =] theorem entails_iff (Γ : Policy) (φ : Formula) :
    S.Entails Γ φ ↔ ∀ B : Base, ∀ U : Resource,
      S.supportsPolicy B U Γ → S.supportsFormula B (S.fill S.idCtx U) φ :=
  ⟨fun h B U hU ↦ h B B le_rfl U hU, fun h _ C _ U hU ↦ h C U hU⟩
/-- Monotonicity of `ResourceSemantics.GenInf` along base extensions `B₁ ≤ B₂`. -/
theorem GenInf.mono_base {S : ResourceSemantics Base Policy Formula Resource CtxResource}
    {B₁ B₂ : Base} (hB : B₁ ≤ B₂) {R : CtxResource} {Γ : Policy} {φ : Formula}
    (h : S.GenInf B₁ R Γ φ) : S.GenInf B₂ R Γ φ := fun C hBC U hU ↦ h C (hB.trans hBC) U hU
/-- Identity transmission law for `ResourceSemantics.GenInf` under an identity context `R`. -/
theorem genInf_refl (B : Base) {R : CtxResource} (hR : ∀ U, S.fill R U = U) {Γ : Policy}
    {φ : Formula} (hemb : ∀ C, B ≤ C → ∀ U, S.supportsPolicy C U Γ → S.supportsFormula C U φ) :
    S.GenInf B R Γ φ := fun C hBC U hU ↦ (hR U).symm ▸ hemb C hBC U hU
/-- Identity transmission law for `ResourceSemantics.Entails`. -/
theorem entails_refl (hid : ∀ U, S.fill S.idCtx U = U) {Γ : Policy} {φ : Formula}
    (hemb : ∀ B U, S.supportsPolicy B U Γ → S.supportsFormula B U φ) : S.Entails Γ φ :=
  fun B ↦ S.genInf_refl B hid fun C _ U hU ↦ hemb C U hU
/-- Sequential policy-execution composition for `ResourceSemantics.GenInf`. -/
theorem GenInf.comp_policy {S : ResourceSemantics Base Policy Formula Resource CtxResource}
    {B : Base} {R₁ R₂ R₁₂ : CtxResource} {Γ Δ : Policy} {φ ψ : Formula}
    (hfill : ∀ U, S.fill R₁₂ U = S.fill R₂ (S.fill R₁ U))
    (hbridge : ∀ C, B ≤ C → ∀ V, S.supportsFormula C V φ → S.supportsPolicy C V Δ)
    (h₁ : S.GenInf B R₁ Γ φ) (h₂ : S.GenInf B R₂ Δ ψ) : S.GenInf B R₁₂ Γ ψ :=
  fun C hBC U hU ↦ hfill U ▸ h₂ C hBC (S.fill R₁ U) (hbridge C hBC _ (h₁ C hBC U hU))
/-- Transitivity of `ResourceSemantics.Entails` along policy-bridged assertions. -/
theorem Entails.trans_policy {S : ResourceSemantics Base Policy Formula Resource CtxResource}
    (hid : ∀ U, S.fill S.idCtx U = U) {Γ Δ : Policy} {φ ψ : Formula}
    (hbridge : ∀ B V, S.supportsFormula B V φ → S.supportsPolicy B V Δ)
    (h₁ : S.Entails Γ φ) (h₂ : S.Entails Δ ψ) : S.Entails Γ ψ :=
  fun B ↦ (h₁ B).comp_policy (fun U ↦ (hid (S.fill S.idCtx U)).symm)
    (fun C _ V hV ↦ hbridge C V hV) (h₂ B)
end ResourceSemantics

variable {α : Type u}

/-! ### Instantiation on IPL, IMALL, and BI -/

/-- Sandqvist's base-extension semantics for IPL as an instance of `ResourceSemantics`. -/
def iplResourceSemantics (α : Type u) :
    ResourceSemantics (IntFormula.AtomicBase α) (Set (IntFormula α)) (IntFormula α) PUnit PUnit :=
  ⟨fun _ _ ↦ PUnit.unit, PUnit.unit, fun B _ ↦ IntFormula.BaseSupportsCtx B,
    fun B _ ↦ IntFormula.BaseSupports B⟩
/-- Definitional unfolding of `iplResourceSemantics`. -/
theorem iplResourceSemantics_def (α : Type u) : iplResourceSemantics α =
    ⟨fun _ _ ↦ PUnit.unit, PUnit.unit, fun B _ ↦ IntFormula.BaseSupportsCtx B,
      fun B _ ↦ IntFormula.BaseSupports B⟩ := by rfl
/-- Contextual support consequence for `iplResourceSemantics` is `IntFormula.BaseEntailsIn`. -/
@[simp] theorem iplResourceSemantics_genInf_iff (B : IntFormula.AtomicBase α)
    (Γ : Set (IntFormula α)) (φ : IntFormula α) :
    (iplResourceSemantics α).GenInf B PUnit.unit Γ φ ↔ IntFormula.BaseEntailsIn B Γ φ :=
  ⟨fun h C hBC hΓ ↦ h C hBC PUnit.unit hΓ, fun h C hBC _ hΓ ↦ h C hBC hΓ⟩
/-- Global entailment for `iplResourceSemantics` is `IntFormula.BaseEntails`. -/
@[simp] theorem iplResourceSemantics_entails_iff (Γ : Set (IntFormula α)) (φ : IntFormula α) :
    (iplResourceSemantics α).Entails Γ φ ↔ IntFormula.BaseEntails Γ φ :=
  forall_congr' fun B ↦ iplResourceSemantics_genInf_iff B Γ φ

/-- Base-extension semantics for IMALL as an instance of `ResourceSemantics`. -/
def imallResourceSemantics (α : Type u) :
    ResourceSemantics (LinearAtomicBase α) (Multiset (IMALLFormula α)) (IMALLFormula α)
      (Multiset α) (Multiset α) :=
  ⟨(· + ·), 0, IMALLFormula.BaseSupportsCtx, IMALLFormula.BaseSupports⟩
/-- Definitional unfolding of `imallResourceSemantics`. -/
theorem imallResourceSemantics_def (α : Type u) : imallResourceSemantics α =
    ⟨(· + ·), 0, IMALLFormula.BaseSupportsCtx, IMALLFormula.BaseSupports⟩ := by rfl
/-- Contextual consequence for `imallResourceSemantics` is `IMALLFormula.BaseEntailsIn`. -/
@[simp] theorem imallResourceSemantics_genInf_iff (B : LinearAtomicBase α) (P : Multiset α)
    (Γ : Multiset (IMALLFormula α)) (φ : IMALLFormula α) :
    (imallResourceSemantics α).GenInf B P Γ φ ↔ IMALLFormula.BaseEntailsIn B P Γ φ := Iff.rfl
/-- Global entailment for `imallResourceSemantics` is `IMALLFormula.BaseEntails`. -/
@[simp] theorem imallResourceSemantics_entails_iff (Γ : Multiset (IMALLFormula α))
    (φ : IMALLFormula α) :
    (imallResourceSemantics α).Entails Γ φ ↔ IMALLFormula.BaseEntails Γ φ := Iff.rfl

/-- Base-extension semantics for BI as an instance of `ResourceSemantics`. -/
def biResourceSemantics (α : Type u) :
    ResourceSemantics (BunchAtomicBase α) (Bunch (BIFormula α)) (BIFormula α)
      (Bunch α) (BunchContext α) :=
  ⟨BunchContext.fill, .hole, fun B U Γ ↦ Γ.BaseSupports B U, fun B U φ ↦ φ.BaseSupports B U⟩
/-- Definitional unfolding of `biResourceSemantics`. -/
theorem biResourceSemantics_def (α : Type u) : biResourceSemantics α =
    ⟨BunchContext.fill, .hole, fun B U Γ ↦ Γ.BaseSupports B U,
      fun B U φ ↦ φ.BaseSupports B U⟩ := by rfl
/-- Contextual support consequence for `biResourceSemantics` is `Bunch.BaseEntailsIn`. -/
@[simp] theorem biResourceSemantics_genInf_iff (B : BunchAtomicBase α) (R : BunchContext α)
    (Γ : Bunch (BIFormula α)) (φ : BIFormula α) :
    (biResourceSemantics α).GenInf B R Γ φ ↔ Γ.BaseEntailsIn B R φ := Iff.rfl
/-- Global entailment for `biResourceSemantics` is `Bunch.BaseEntails`. -/
@[simp] theorem biResourceSemantics_entails_iff (Γ : Bunch (BIFormula α)) (φ : BIFormula α) :
    (biResourceSemantics α).Entails Γ φ ↔ Γ.BaseEntails φ := Iff.rfl

/-- Unified inferentialist resource-semantics thesis across IPL, IMALL, and BI. -/
theorem inferentialist_unification_thesis (α : Type u)
    (Bᵢ : IntFormula.AtomicBase α) (Γᵢ : Set (IntFormula α)) (φᵢ : IntFormula α)
    (Bₗ : LinearAtomicBase α) (P : Multiset α) (Γₗ : Multiset (IMALLFormula α))
    (φₗ : IMALLFormula α) (Bᵦ : BunchAtomicBase α) (R : BunchContext α)
    (Γᵦ : Bunch (BIFormula α)) (φᵦ : BIFormula α) :
    ((iplResourceSemantics α).GenInf Bᵢ PUnit.unit Γᵢ φᵢ ↔ IntFormula.BaseEntailsIn Bᵢ Γᵢ φᵢ) ∧
    ((imallResourceSemantics α).GenInf Bₗ P Γₗ φₗ ↔ IMALLFormula.BaseEntailsIn Bₗ P Γₗ φₗ) ∧
    ((biResourceSemantics α).GenInf Bᵦ R Γᵦ φᵦ ↔ Γᵦ.BaseEntailsIn Bᵦ R φᵦ) :=
  ⟨iplResourceSemantics_genInf_iff Bᵢ Γᵢ φᵢ, Iff.rfl, Iff.rfl⟩

/-! ### Vending Machine & Number-of-Uses in IPL and IMALL -/

/-- In IPL, `{euro → choc} ⊢ euro → (choc ∧ choc)` duplicates chocolates from a single euro. -/
theorem ipl_vending_duplicates (euro choc : α) :
    IntProvable ({IntFormula.imp (.var euro) (.var choc)} : Set (IntFormula α))
      (.imp (.var euro) (.and (.var choc) (.var choc))) :=
  IntProvable.imp_and_iff.mpr ⟨.hyp (Set.mem_singleton _), .hyp (Set.mem_singleton _)⟩
/-- Base-extension semantic counterpart of `ipl_vending_duplicates`. -/
theorem ipl_vending_duplicates_baseEntails (euro choc : α) :
    IntFormula.BaseEntails ({IntFormula.imp (.var euro) (.var choc)} : Set (IntFormula α))
      (.imp (.var euro) (.and (.var choc) (.var choc))) :=
  (ipl_vending_duplicates euro choc).baseEntails
/-- In IMALL, any base `V` supporting `{euro ⊸ choc}` at `0` supports `choc` at `{euro}`. -/
theorem imall_vending_one_euro {V : LinearAtomicBase α} {euro choc : α}
    (hV : IMALLFormula.BaseSupportsCtx V 0 {.lolli (.var euro) (.var choc)}) :
    IMALLFormula.BaseSupports V {euro} (.var choc) := by
  have hlolli := (IMALLFormula.baseSupportsCtx_singleton V 0 _).mp hV
  simpa using hlolli V Set.Subset.rfl {euro} (.ref euro)
/-- Two linear instances of `euro ⊸ choc` derive `(euro ⊗ euro) ⊸ (choc ⊗ choc)` in IMALL. -/
theorem imall_vending_two_euros (euro choc : α) :
    IMALLDeriv ({.lolli (.var euro) (.var choc), .lolli (.var euro) (.var choc)})
      (.lolli (.tensor (.var euro) (.var euro)) (.tensor (.var choc) (.var choc))) := by
  let f : IMALLFormula α := .lolli (.var euro) (.var choc)
  have hstep : IMALLDeriv (f ::ₘ {.var euro}) (.var choc) := by
    simpa [Multiset.singleton_add] using IMALLDeriv.lolliElim (.id f) (.id (.var euro))
  have heq : (f ::ₘ {.var euro}) + (f ::ₘ {.var euro}) =
      (.var euro) ::ₘ (.var euro) ::ₘ f ::ₘ {f} := by
    simp [← Multiset.singleton_add, add_left_comm, add_comm]
  exact .lolliIntro (Multiset.singleton_add _ _ ▸
    IMALLDeriv.tensorElim (.id _) (heq ▸ IMALLDeriv.tensorIntro hstep hstep))
/-- Base-extension semantic soundness of `imall_vending_two_euros`. -/
theorem imall_vending_two_euros_baseEntails (euro choc : α) :
    IMALLFormula.BaseEntails ({.lolli (.var euro) (.var choc), .lolli (.var euro) (.var choc)})
      (.lolli (.tensor (.var euro) (.var euro)) (.tensor (.var choc) (.var choc))) :=
  (imall_vending_two_euros euro choc).baseEntails

/-- Atomic linear base policy `{euro ⊢ choc}` for the vending machine. -/
def vendingBase (euro choc : α) : LinearAtomicBase α := {LinearAtomicRule.rule choc [[(0, euro)]]}
/-- Definitional unfolding of `vendingBase`. -/
theorem vendingBase_def (euro choc : α) :
    vendingBase euro choc = {LinearAtomicRule.rule choc [[(0, euro)]]} := by rfl

private lemma linearBaseDerives_vending_step {B : LinearAtomicBase α} {euro choc : α}
    (hB : vendingBase euro choc ⊆ B) {U : Multiset α} (hU : LinearBaseDerives B U euro) :
    LinearBaseDerives B U choc := by
  simpa using LinearBaseDerives.ruleAppList [(U, [(0, euro)])] (hB (Set.mem_singleton _))
    fun g hg pr hpr ↦ by
      rcases List.mem_singleton.mp hg with rfl; rcases List.mem_singleton.mp hpr with rfl
      simpa using hU

/-- The atomic vending-machine base `vendingBase euro choc` supports `euro ⊸ choc` at `0`. -/
theorem vendingBase_supports_lolli (euro choc : α) :
    IMALLFormula.BaseSupports (vendingBase euro choc) 0 (.lolli (.var euro) (.var choc)) := by
  rw [IMALLFormula.baseSupports_lolli]; intro C hBC U hU
  rw [zero_add, IMALLFormula.baseSupports_var]; exact linearBaseDerives_vending_step hBC hU
/-- Reusable `euro ⊢ choc` in `vendingBase euro choc` supports `(euro ⊗ euro) ⊸ (choc ⊗ choc)`. -/
theorem vendingBase_supports_two_euros (euro choc : α) :
    IMALLFormula.BaseSupports (vendingBase euro choc) 0
      (.lolli (.tensor (.var euro) (.var euro)) (.tensor (.var choc) (.var choc))) := by
  rw [IMALLFormula.baseSupports_lolli]; intro C hBC U hU
  rw [zero_add, IMALLFormula.baseSupports_tensor]; intro D hCD W p hpre
  refine (IMALLFormula.baseSupports_tensor C U (.var euro) (.var euro)).mp hU D hCD W p
    fun E hDE V ⟨V₁, V₂, hV, hV₁, hV₂⟩ ↦ hpre E hDE V
      ⟨V₁, V₂, hV, linearBaseDerives_vending_step (hBC.trans (hCD.trans hDE)) hV₁,
        linearBaseDerives_vending_step (hBC.trans (hCD.trans hDE)) hV₂⟩

private def vendingParityBase (euro choc : α) : LinearAtomicBase α :=
  {LinearAtomicRule.rule choc [[(0, euro)]],
   LinearAtomicRule.rule euro [[(0, choc)], [(0, choc)], [(0, choc)]]}
private lemma vendingParityBase_card_mod_two {euro choc : α} {M : Multiset α} {q : α}
    (h : LinearBaseDerives (vendingParityBase euro choc) M q) : M.card % 2 = 1 := by
  induction h with
  | ref _ => simp
  | axiomApp hmem =>
    rcases hmem with h₁ | h₂ <;> [exact absurd (congrArg LinearAtomicRule.premises h₁) nofun;
      exact absurd (congrArg LinearAtomicRule.premises h₂) nofun]
  | @ruleApp _ groups hmem C _ ih =>
    rcases hmem with h₁ | h₂
    · have hg : groups = [[(0, euro)]] := congrArg LinearAtomicRule.premises h₁
      subst hg; simpa using ih 0 (0, euro) (by simp)
    · have hg : groups = [[(0, choc)], [(0, choc)], [(0, choc)]] :=
        congrArg LinearAtomicRule.premises h₂
      subst hg
      have h0 : (C 0).card % 2 = 1 := by simpa using ih 0 (0, choc) (by simp)
      have h1 : (C 1).card % 2 = 1 := by simpa using ih 1 (0, choc) (by simp)
      have h2 : (C 2).card % 2 = 1 := by simpa using ih 2 (0, choc) (by simp)
      have hsum : (∑ i, C i).card = (C 0).card + (C 1).card + (C 2).card := by
        change (∑ i : Fin 3, C i).card = _; rw [Fin.sum_univ_three]; simp
      omega
/-- The vending-machine base `vendingBase euro choc` refutes `euro ⊸ (choc ⊗ choc)` at `0`. -/
theorem not_vendingBase_supports_free_choc (euro choc : α) :
    ¬ IMALLFormula.BaseSupports (vendingBase euro choc) 0
      (.lolli (.var euro) (.tensor (.var choc) (.var choc))) := fun h ↦ by
  have htensor : IMALLFormula.BaseSupports (vendingBase euro choc) {euro}
      (.tensor (.var choc) (.var choc)) := by
    simpa using h (vendingBase euro choc) Set.Subset.rfl {euro} (LinearBaseDerives.ref euro)
  have hder : LinearBaseDerives (vendingParityBase euro choc) ({euro} + {choc}) euro := by
    refine (IMALLFormula.baseSupports_tensor _ _ _ _).mp htensor (vendingParityBase euro choc)
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) {choc} euro
      fun D hED V ⟨V₁, V₂, hV, hV₁, hV₂⟩ ↦ ?_
    rw [hV, ← add_assoc]; simpa [add_assoc] using LinearBaseDerives.ruleAppList
      [({choc}, [(0, choc)]), (V₁, [(0, choc)]), (V₂, [(0, choc)])]
      (hED (Or.inr (Set.mem_singleton _))) fun g hg pr hpr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> rcases List.mem_singleton.mp hpr with rfl
        exacts [by simpa using LinearBaseDerives.ref choc, by simpa using hV₁, by simpa using hV₂]
  have hmod := vendingParityBase_card_mod_two hder; simp at hmod
/-- In IMALL base-extension semantics, `{euro ⊸ choc}` never entails `euro ⊸ (choc ⊗ choc)`. -/
theorem imall_vending_no_free_choc_baseEntails (euro choc : α) :
    ¬ IMALLFormula.BaseEntails ({.lolli (.var euro) (.var choc)} : Multiset (IMALLFormula α))
      (.lolli (.var euro) (.tensor (.var choc) (.var choc))) := fun h ↦
  not_vendingBase_supports_free_choc euro choc <| by
    have hctx := (IMALLFormula.baseSupportsCtx_singleton _ 0 _).mpr
      (vendingBase_supports_lolli euro choc)
    simpa using h (vendingBase euro choc) (vendingBase euro choc) Set.Subset.rfl 0 hctx
/-- In IMALL natural deduction, `{euro ⊸ choc}` never derives `euro ⊸ (choc ⊗ choc)`. -/
theorem imall_vending_no_free_choc (euro choc : α) :
    ¬ IMALLDeriv ({.lolli (.var euro) (.var choc)} : Multiset (IMALLFormula α))
      (.lolli (.var euro) (.tensor (.var choc) (.var choc))) :=
  fun h ↦ imall_vending_no_free_choc_baseEntails euro choc h.baseEntails

/-! ### Tensor of Atoms, Atomic Simulation Rules, and Additive Choice -/

/-- Atomic cut admissibility for Bierman–Negri linear base derivability `LinearBaseDerives`. -/
theorem linearBaseDerives_cut {B : LinearAtomicBase α} {V M : Multiset α} {p q : α}
    (hV : LinearBaseDerives B V p) (hq : LinearBaseDerives B (M + {p}) q) :
    LinearBaseDerives B (M + V) q := by
  classical
  suffices ∀ (R : Multiset α) (q' : α), LinearBaseDerives B R q' →
      ∀ M' : Multiset α, R = M' + {p} → LinearBaseDerives B (M' + V) q' from
    this (M + {p}) q hq M rfl
  intro R q' hR; induction hR with
  | ref _ =>
    intro M' hEq; have hc := congrArg Multiset.card hEq
    rw [Multiset.card_singleton, Multiset.card_add, Multiset.card_singleton] at hc
    rw [Multiset.card_eq_zero.mp (by omega : M'.card = 0), zero_add] at hEq ⊢
    exact (Multiset.singleton_inj.mp hEq) ▸ hV
  | axiomApp _ => intro M' hEq; have hc := congrArg Multiset.card hEq; simp at hc
  | @ruleApp _ groups hr C hpre ih =>
    intro M' hEq
    obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_sum.mp (hEq ▸
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self p)) : p ∈ ∑ i, C i)
    obtain ⟨C₀, hC₀⟩ := Multiset.exists_cons_of_mem hi₀
    have hC₀_eq : C i₀ = C₀ + {p} := by rw [hC₀, add_comm, Multiset.singleton_add]
    have hM' : M' = C₀ + ∑ i ∈ Finset.univ.erase i₀, C i := add_right_cancel <| hEq.symm.trans <|
      by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hC₀_eq, add_right_comm]
    let C' : Fin groups.length → Multiset α := Function.update C i₀ (C₀ + V)
    have hsum' : (∑ i : Fin groups.length, C' i) = M' + V := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have herase : (∑ i ∈ Finset.univ.erase i₀, C' i) = ∑ i ∈ Finset.univ.erase i₀, C i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      simp only [C', Function.update_self]; rw [herase, hM', add_right_comm]
    rw [← hsum']; refine LinearBaseDerives.ruleApp hr C' fun i pr hpr ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp only [C', Function.update_self]; rw [add_right_comm]
      exact ih i pr hpr (C₀ + pr.1) (by rw [hC₀_eq, add_right_comm])
    · simp only [C', Function.update_of_ne hi]; exact hpre i pr hpr

/-- Right-associated tensor product `p₁ ⊗ ⋯ ⊗ pₙ` of a list of atoms `ps : List α` in IMALL. -/
def tensorAtoms : List α → IMALLFormula α
  | [] => .one | p :: ps => .tensor (.var p) (tensorAtoms ps)
/-- Empty list of atoms maps to `.one` under `tensorAtoms`. -/
@[simp] theorem tensorAtoms_nil (α : Type u) : tensorAtoms ([] : List α) = .one := by rfl
/-- Cons cell `p :: ps` maps to `.tensor (.var p) (tensorAtoms ps)` under `tensorAtoms`. -/
@[simp] theorem tensorAtoms_cons (p : α) (ps : List α) :
    tensorAtoms (p :: ps) = .tensor (.var p) (tensorAtoms ps) := by rfl
private lemma baseSupports_tensor_intro {B : LinearAtomicBase α} {S₁ S₂ : Multiset α}
    {φ ψ : IMALLFormula α} (h₁ : IMALLFormula.BaseSupports B S₁ φ)
    (h₂ : IMALLFormula.BaseSupports B S₂ ψ) :
    IMALLFormula.BaseSupports B (S₁ + S₂) (.tensor φ ψ) := by
  rw [IMALLFormula.baseSupports_tensor]; intro C hBC U p hpre; rw [add_comm]
  exact hpre C Set.Subset.rfl (S₁ + S₂) ⟨S₁, S₂, rfl, h₁.mono_base hBC, h₂.mono_base hBC⟩
/-- Every multiset `Multiset.ofList ps` supports `tensorAtoms ps` in any base `B`. -/
theorem baseSupports_ofList_tensorAtoms (B : LinearAtomicBase α) (ps : List α) :
    IMALLFormula.BaseSupports B (Multiset.ofList ps) (tensorAtoms ps) := by
  induction ps with
  | nil => rw [tensorAtoms_nil, IMALLFormula.baseSupports_one]; intro _ _ _ _ hp; simpa using hp
  | cons p ps ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, tensorAtoms_cons]
    exact baseSupports_tensor_intro (LinearBaseDerives.ref p) ih
/-- Reduction of `(tensorAtoms ps) ⊸ q` support at `S` to `S + Multiset.ofList ps ⊢_B q`. -/
theorem baseSupports_tensorAtoms_lolli_var_iff (B : LinearAtomicBase α) (S : Multiset α)
    (ps : List α) (q : α) :
    IMALLFormula.BaseSupports B S (.lolli (tensorAtoms ps) (.var q)) ↔
      LinearBaseDerives B (S + Multiset.ofList ps) q := by
  refine ⟨fun h ↦ (IMALLFormula.baseSupports_var B _ q).mp
    (h B Set.Subset.rfl _ (baseSupports_ofList_tensorAtoms B ps)), ?_⟩
  induction ps generalizing B S with
  | nil =>
    intro hder; simp only [Multiset.coe_nil, add_zero] at hder
    rw [tensorAtoms_nil, IMALLFormula.baseSupports_lolli]; intro C hBC U hU
    rw [IMALLFormula.baseSupports_var, add_comm]
    exact (IMALLFormula.baseSupports_one C U).mp hU C Set.Subset.rfl S q (hder.mono_base hBC)
  | cons p ps ih =>
    intro hder
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, ← add_assoc, add_right_comm] at hder
    rw [tensorAtoms_cons, IMALLFormula.baseSupports_lolli]; intro C hBC U hU
    rw [IMALLFormula.baseSupports_var, add_comm]
    refine (IMALLFormula.baseSupports_tensor C U _ _).mp hU C Set.Subset.rfl S q
      fun D hCD V ⟨V₁, V₂, hV, hV₁, hV₂⟩ ↦ ?_
    have hcut : LinearBaseDerives D ((S + V₁) + Multiset.ofList ps) q := by
      rw [add_right_comm]; exact linearBaseDerives_cut hV₁ (hder.mono_base (hBC.trans hCD))
    have hrec := ih D (S + V₁) hcut D Set.Subset.rfl V₂ hV₂
    rwa [IMALLFormula.baseSupports_var, add_assoc, ← hV] at hrec
/-- Atomic intro/elim rule family `tensorSimRules ps q_φ` simulating `tensorAtoms ps` by `q_φ`. -/
def tensorSimRules (ps : List α) (q_φ : α) : LinearAtomicBase α :=
  {LinearAtomicRule.rule q_φ (ps.map fun p ↦ [(0, p)])} ∪
    Set.range fun x : α ↦ LinearAtomicRule.rule x [[(0, q_φ)], [(Multiset.ofList ps, x)]]
/-- Definitional unfolding of `tensorSimRules`. -/
theorem tensorSimRules_def (ps : List α) (q_φ : α) :
    tensorSimRules ps q_φ = {LinearAtomicRule.rule q_φ (ps.map fun p ↦ [(0, p)])} ∪
      Set.range fun x : α ↦
        LinearAtomicRule.rule x [[(0, q_φ)], [(Multiset.ofList ps, x)]] := by rfl
private lemma sum_map_singleton_eq_ofList (ps : List α) :
    (ps.map fun p ↦ ({p} : Multiset α)).sum = Multiset.ofList ps := by
  induction ps with
  | nil => rfl | cons p ps ih => simp [ih, ← Multiset.cons_coe, Multiset.singleton_add]
private lemma linearBaseDerives_ofList_sim {X : LinearAtomicBase α} {ps : List α} {q_φ : α}
    (hX : tensorSimRules ps q_φ ⊆ X) : LinearBaseDerives X (Multiset.ofList ps) q_φ := by
  let groups := ps.map fun p ↦ (({p} : Multiset α), [((0 : Multiset α), p)])
  have hmem : LinearAtomicRule.rule q_φ (groups.map Prod.snd) ∈ X := by
    simpa [groups, Function.comp_def] using hX (Or.inl (Set.mem_singleton _))
  have hsum : (groups.map Prod.fst).sum = Multiset.ofList ps := by
    simpa [groups, Function.comp_def] using sum_map_singleton_eq_ofList ps
  rw [← hsum]; refine LinearBaseDerives.ruleAppList groups hmem fun g hg pr hpr ↦ ?_
  simp only [groups, List.mem_map] at hg; rcases hg with ⟨p, _, rfl⟩
  rcases List.mem_singleton.mp hpr with rfl; simpa using LinearBaseDerives.ref p
private lemma sim_elim_step {Y : LinearAtomicBase α} {ps : List α} {q_φ x : α} {S U : Multiset α}
    (hY : tensorSimRules ps q_φ ⊆ Y) (hS : LinearBaseDerives Y S q_φ)
    (hbody : LinearBaseDerives Y (U + Multiset.ofList ps) x) : LinearBaseDerives Y (S + U) x := by
  simpa using LinearBaseDerives.ruleAppList
    [(S, [(0, q_φ)]), (U, [(Multiset.ofList ps, x)])] (hY (Or.inr ⟨x, rfl⟩)) fun g hg pr hpr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> rcases List.mem_singleton.mp hpr with rfl
      exacts [by simpa using hS, hbody]

/-- Under `tensorSimRules ps q_φ ⊆ X`, `S` supports `tensorAtoms ps` iff `S` derives `q_φ`. -/
theorem baseSupports_tensorAtoms_iff_sim {X : LinearAtomicBase α} {ps : List α} {q_φ : α}
    (hX : tensorSimRules ps q_φ ⊆ X) (S : Multiset α) :
    IMALLFormula.BaseSupports X S (tensorAtoms ps) ↔ LinearBaseDerives X S q_φ := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · have hlolli : IMALLFormula.BaseSupports X 0 (.lolli (tensorAtoms ps) (.var q_φ)) := by
      rw [baseSupports_tensorAtoms_lolli_var_iff, zero_add]; exact linearBaseDerives_ofList_sim hX
    simpa using hlolli X Set.Subset.rfl S hS
  · cases ps with
    | nil =>
      rw [tensorAtoms_nil, IMALLFormula.baseSupports_one]; intro Y hXY U x hx
      exact sim_elim_step (hX.trans hXY) (hS.mono_base hXY) (by simpa using hx)
    | cons p ps' =>
      rw [tensorAtoms_cons, IMALLFormula.baseSupports_tensor]; intro Y hXY U x hpre
      refine sim_elim_step (hX.trans hXY) (hS.mono_base hXY) ?_
      rw [← Multiset.cons_coe, ← Multiset.singleton_add]
      exact hpre Y Set.Subset.rfl ({p} + Multiset.ofList ps')
        ⟨{p}, Multiset.ofList ps', rfl, .ref p, baseSupports_ofList_tensorAtoms Y ps'⟩
/-- Under `tensorSimRules ps q_φ ⊆ X`, `(tensorAtoms ps) ⊸ q` at `S` is `S + {q_φ} ⊢_X q`. -/
theorem baseSupports_tensorAtoms_lolli_iff_sim {X : LinearAtomicBase α} {ps : List α} {q_φ q : α}
    (hX : tensorSimRules ps q_φ ⊆ X) (S : Multiset α) :
    IMALLFormula.BaseSupports X S (.lolli (tensorAtoms ps) (.var q)) ↔
      LinearBaseDerives X (S + {q_φ}) q := by
  rw [IMALLFormula.baseSupports_lolli]
  refine ⟨fun h ↦ (IMALLFormula.baseSupports_var X _ q).mp
    (h X Set.Subset.rfl {q_φ} ((baseSupports_tensorAtoms_iff_sim hX {q_φ}).mpr (.ref q_φ))),
    fun h Y hXY U hU ↦ linearBaseDerives_cut
      ((baseSupports_tensorAtoms_iff_sim (hX.trans hXY) U).mp hU) (h.mono_base hXY)⟩
/-- Contextual consequence into `φ & ψ` requires shared resources supporting both `φ` and `ψ`. -/
@[simp] theorem baseEntailsIn_with_iff (B : LinearAtomicBase α) (S : Multiset α)
    (Γ : Multiset (IMALLFormula α)) (φ ψ : IMALLFormula α) :
    IMALLFormula.BaseEntailsIn B S Γ (.«with» φ ψ) ↔
      IMALLFormula.BaseEntailsIn B S Γ φ ∧ IMALLFormula.BaseEntailsIn B S Γ ψ :=
  ⟨fun h ↦ ⟨fun C hBC U hU ↦ (h C hBC U hU).1, fun C hBC U hU ↦ (h C hBC U hU).2⟩,
   fun ⟨h₁, h₂⟩ C hBC U hU ↦ ⟨h₁ C hBC U hU, h₂ C hBC U hU⟩⟩
/-- Non-deterministic choice law for `⊕`: `{φ ⊕ ψ}` entails `χ` iff `{φ}` and `{ψ}` entail `χ`. -/
@[simp] theorem baseEntailsIn_plus_singleton_iff (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ χ : IMALLFormula α) :
    IMALLFormula.BaseEntailsIn B S {.plus φ ψ} χ ↔
      IMALLFormula.BaseEntailsIn B S {φ} χ ∧ IMALLFormula.BaseEntailsIn B S {ψ} χ := by
  refine ⟨fun h ↦ ⟨fun C hBC U hU ↦ h C hBC U ?_, fun C hBC U hU ↦ h C hBC U ?_⟩,
    fun ⟨hφ, hψ⟩ C hBC U hU ↦ ?_⟩
  · rw [IMALLFormula.baseSupportsCtx_singleton] at hU ⊢
    exact fun D hCD W p h₁ _ ↦ add_comm W U ▸ h₁ D Set.Subset.rfl U (hU.mono_base hCD)
  · rw [IMALLFormula.baseSupportsCtx_singleton] at hU ⊢
    exact fun D hCD W p _ h₂ ↦ add_comm W U ▸ h₂ D Set.Subset.rfl U (hU.mono_base hCD)
  · rw [IMALLFormula.baseSupportsCtx_singleton] at hU; rw [add_comm]
    exact hU.plus_elim (fun D hCD V hV ↦ hφ D (hBC.trans hCD) V
        ((IMALLFormula.baseSupportsCtx_singleton D V φ).mpr hV))
      (fun D hCD V hV ↦ hψ D (hBC.trans hCD) V
        ((IMALLFormula.baseSupportsCtx_singleton D V ψ).mpr hV))

/-! ### Ordered-Monoid Kripke Resource Semantics for BI -/

/-- Ordered-monoid Kripke satisfaction `MonoidSatisfies v m φ` (`m ⊨ φ`) under `v`. -/
def MonoidSatisfies {M α : Type*} [AddCommMonoid M] [Preorder M]
    (v : α → UpperSet M) : M → BIFormula α → Prop
  | m, .var p => m ∈ v p | _, .top => True | _, .bot => False
  | m, .and φ ψ => MonoidSatisfies v m φ ∧ MonoidSatisfies v m ψ
  | m, .or φ ψ => MonoidSatisfies v m φ ∨ MonoidSatisfies v m ψ
  | m, .imp φ ψ => ∀ n : M, m ≤ n → MonoidSatisfies v n φ → MonoidSatisfies v n ψ
  | m, .mtop => (0 : M) ≤ m
  | m, .mand φ ψ => ∃ n₁ n₂ : M, n₁ + n₂ ≤ m ∧ MonoidSatisfies v n₁ φ ∧ MonoidSatisfies v n₂ ψ
  | m, .wand φ ψ => ∀ n : M, MonoidSatisfies v n φ → MonoidSatisfies v (m + n) ψ

section MonoidSatisfiesAPI
variable {M β : Type*} [AddCommMonoid M] [Preorder M] (v : β → UpperSet M) (m : M)
/-- Atomic clause of `MonoidSatisfies`. -/
@[simp] theorem monoidSatisfies_var (p : β) : MonoidSatisfies v m (.var p) ↔ m ∈ v p := Iff.rfl
/-- Additive verum `top` holds at every resource `m`. -/
@[simp] theorem monoidSatisfies_top : MonoidSatisfies v m (.top : BIFormula β) := trivial
/-- Additive falsum `bot` never holds at any resource `m`. -/
@[simp] theorem monoidSatisfies_bot : ¬ MonoidSatisfies v m (.bot : BIFormula β) := id
/-- Additive conjunction clause of `MonoidSatisfies`. -/
@[simp] theorem monoidSatisfies_and (φ ψ : BIFormula β) :
    MonoidSatisfies v m (.and φ ψ) ↔ MonoidSatisfies v m φ ∧ MonoidSatisfies v m ψ := Iff.rfl
/-- Additive disjunction clause of `MonoidSatisfies`. -/
@[simp] theorem monoidSatisfies_or (φ ψ : BIFormula β) :
    MonoidSatisfies v m (.or φ ψ) ↔ MonoidSatisfies v m φ ∨ MonoidSatisfies v m ψ := Iff.rfl
/-- Additive implication clause of `MonoidSatisfies`. -/
@[simp] theorem monoidSatisfies_imp (φ ψ : BIFormula β) :
    MonoidSatisfies v m (.imp φ ψ) ↔
      ∀ n : M, m ≤ n → MonoidSatisfies v n φ → MonoidSatisfies v n ψ := Iff.rfl
/-- Multiplicative unit clause of `MonoidSatisfies`. -/
@[simp] theorem monoidSatisfies_mtop :
    MonoidSatisfies v m (.mtop : BIFormula β) ↔ (0 : M) ≤ m := Iff.rfl
/-- Multiplicative conjunction clause of `MonoidSatisfies`. -/
@[simp] theorem monoidSatisfies_mand (φ ψ : BIFormula β) :
    MonoidSatisfies v m (.mand φ ψ) ↔
      ∃ n₁ n₂ : M, n₁ + n₂ ≤ m ∧ MonoidSatisfies v n₁ φ ∧ MonoidSatisfies v n₂ ψ := Iff.rfl
/-- Magic wand clause of `MonoidSatisfies`. -/
@[simp] theorem monoidSatisfies_wand (φ ψ : BIFormula β) :
    MonoidSatisfies v m (.wand φ ψ) ↔
      ∀ n : M, MonoidSatisfies v n φ → MonoidSatisfies v (m + n) ψ := Iff.rfl
end MonoidSatisfiesAPI

/-- Persistence of `MonoidSatisfies`: `m ≤ m'` and `m ⊨ φ` imply `m' ⊨ φ`. -/
theorem MonoidSatisfies.mono {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {v : α → UpperSet M} {m m' : M} (hm : m ≤ m') {φ : BIFormula α}
    (h : MonoidSatisfies v m φ) : MonoidSatisfies v m' φ := by
  induction φ generalizing m m' with
  | var p => exact (v p).upper hm h | top => trivial | bot => exact h.elim
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hm h.1, ih₂ hm h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hm) (ih₂ hm)
  | imp _ _ _ _ => exact fun n hmn hφ ↦ h n (hm.trans hmn) hφ | mtop => exact h.trans hm
  | mand _ _ _ _ => rcases h with ⟨n₁, n₂, hs, h₁, h₂⟩; exact ⟨n₁, n₂, hs.trans hm, h₁, h₂⟩
  | wand _ _ _ ih₂ => exact fun n hn ↦ ih₂ (add_le_add_left hm n) (h n hn)

/-- Natural-number euro valuation where `chocA` costs `2€` and `chocB` costs `3€`. -/
noncomputable def vendingMonoidVal (chocA chocB : α) : α → UpperSet ℕ := fun p ↦ by
  classical exact if p = chocA then UpperSet.Ici 2 else if p = chocB then UpperSet.Ici 3 else ⊤
/-- Value of `vendingMonoidVal chocA chocB` at `chocA` is `UpperSet.Ici 2`. -/
@[simp] theorem vendingMonoidVal_chocA (chocA chocB : α) :
    vendingMonoidVal chocA chocB chocA = UpperSet.Ici 2 := by simp [vendingMonoidVal]
/-- Value of `vendingMonoidVal chocA chocB` at `chocB` (`chocA ≠ chocB`) is `UpperSet.Ici 3`. -/
@[simp] theorem vendingMonoidVal_chocB {chocA chocB : α} (hne : chocA ≠ chocB) :
    vendingMonoidVal chocA chocB chocB = UpperSet.Ici 3 := by simp [vendingMonoidVal, hne.symm]
/-- On `(ℕ, ≤, +, 0)`, `2€` suffice for `chocA` (`2 ⊨ A`). -/
theorem bi_monoid_vending_two_chocA (chocA chocB : α) :
    MonoidSatisfies (vendingMonoidVal chocA chocB) 2 (.var chocA) := by simp
/-- On `(ℕ, ≤, +, 0)`, `3€` suffice for `chocA ∧ chocB` (`3 ⊨ A ∧ B`) by persistence. -/
theorem bi_monoid_vending_three_shared {chocA chocB : α} (hne : chocA ≠ chocB) :
    MonoidSatisfies (vendingMonoidVal chocA chocB) 3 (.and (.var chocA) (.var chocB)) := by
  simp [hne]
/-- On `(ℕ, ≤, +, 0)`, `3€` cannot buy `chocA` and `chocB` separately (`¬ (3 ⊨ A * B)`). -/
theorem bi_monoid_vending_three_not_sep {chocA chocB : α} (hne : chocA ≠ chocB) :
    ¬ MonoidSatisfies (vendingMonoidVal chocA chocB) 3 (.mand (.var chocA) (.var chocB)) := by
  simp only [monoidSatisfies_mand, monoidSatisfies_var, vendingMonoidVal_chocA,
    vendingMonoidVal_chocB hne, UpperSet.mem_Ici_iff]; rintro ⟨_, _, hsum, h₁, h₂⟩; omega
/-- On `(ℕ, ≤, +, 0)`, `5€` split into `2€ + 3€` to buy `chocA` and `chocB` separately. -/
theorem bi_monoid_vending_five_sep {chocA chocB : α} (hne : chocA ≠ chocB) :
    MonoidSatisfies (vendingMonoidVal chocA chocB) 5 (.mand (.var chocA) (.var chocB)) := by
  simp only [monoidSatisfies_mand, monoidSatisfies_var, vendingMonoidVal_chocA,
    vendingMonoidVal_chocB hne, UpperSet.mem_Ici_iff]; exact ⟨2, 3, le_rfl, le_rfl, le_rfl⟩

/-! ### BI Base-Extension Sharing/Separation and Process Implications -/

/-- BI vending machine: supporting `euro -* choc` at `.mulUnit` yields `choc` at `.leaf euro`. -/
theorem bi_vending_one_euro {V : BunchAtomicBase α} {euro choc : α}
    (hV : (Bunch.leaf (BIFormula.wand (.var euro) (.var choc))).BaseSupports V .mulUnit) :
    (BIFormula.var choc).BaseSupports V (.leaf euro) := by
  rw [Bunch.baseSupports_leaf, BIFormula.baseSupports_wand] at hV
  exact (hV V Set.Subset.rfl (.leaf euro) (.taut euro)).of_equiv (.mul_unit_left (.leaf euro))
/-- Additive resource combination `V ; W` refines both `V` and `W`, enabling resource sharing. -/
theorem bi_sharing_bunchExt (V W : Bunch α) : (Bunch.add V W ⪰ V) ∧ (Bunch.add V W ⪰ W) :=
  ⟨BunchExt.add_left V W, BunchExt.add_right V W⟩
/-- Additive policy composition `Γ ; Δ` shares a single resource bunch `U` across components. -/
theorem bi_sharing_policy_supports {B : BunchAtomicBase α} {Γ Δ : Bunch (BIFormula α)}
    {U : Bunch α} (hΓ : Γ.BaseSupports B U) (hΔ : Δ.BaseSupports B U) :
    (Bunch.add Γ Δ).BaseSupports B U := ⟨U, U, BunchExt.refl U, BunchExt.refl U, hΓ, hΔ⟩
/-- Multiplicative policy composition `Γ , Δ` separates resources `U₁` and `U₂`. -/
theorem bi_separation_policy_supports {B : BunchAtomicBase α} {Γ Δ : Bunch (BIFormula α)}
    {U₁ U₂ : Bunch α} (hΓ : Γ.BaseSupports B U₁) (hΔ : Δ.BaseSupports B U₂) :
    (Bunch.mul Γ Δ).BaseSupports B (.mul U₁ U₂) := ⟨U₁, U₂, BunchExt.refl _, hΓ, hΔ⟩

private def branchSizes : Bunch α → Set ℕ
  | .leaf _ => {1} | .addUnit => ∅ | .mulUnit => {0}
  | .add A B => branchSizes A ∪ branchSizes B
  | .mul A B => {k | ∃ m ∈ branchSizes A, ∃ n ∈ branchSizes B, m + n = k}
private lemma branchSizes_equiv {A B : Bunch α} (h : A ≡ B) : branchSizes A = branchSizes B := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_comm _ _ => exact Set.union_comm _ _ | add_assoc _ _ _ => exact Set.union_assoc _ _ _
  | add_unit_left _ => exact Set.empty_union _ | mul_unit_left _ => ext k; simp [branchSizes]
  | mul_comm _ _ =>
    ext k; dsimp only [branchSizes]; exact
      ⟨fun ⟨m, hm, n, hn, hk⟩ ↦ ⟨n, hn, m, hm, add_comm m n ▸ hk⟩,
       fun ⟨n, hn, m, hm, hk⟩ ↦ ⟨m, hm, n, hn, add_comm n m ▸ hk⟩⟩
  | mul_assoc _ _ _ =>
    ext k; dsimp only [branchSizes]; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩
  | add_congr _ _ ih₁ ih₂ | mul_congr _ _ ih₁ ih₂ => simp [branchSizes, ih₁, ih₂]
private lemma branchSizes_context_mono (C : BunchContext α) {A B : Bunch α}
    (h : branchSizes A ⊆ branchSizes B) : branchSizes (C.fill A) ⊆ branchSizes (C.fill B) := by
  induction C with
  | hole => exact h | addLeft _ _ ih => exact Set.union_subset_union_left _ ih
  | addRight _ _ ih => exact Set.union_subset_union_right _ ih
  | mulLeft _ _ ih => rintro _ ⟨m, hm, n, hn, rfl⟩; exact ⟨m, ih hm, n, hn, rfl⟩
  | mulRight _ _ ih => rintro _ ⟨m, hm, n, hn, rfl⟩; exact ⟨m, hm, n, ih hn, rfl⟩
private lemma branchSizes_subset_of_bunchExt {A B : Bunch α} (h : A ⪰ B) :
    branchSizes B ⊆ branchSizes A := by
  induction h with
  | weakening C _ _ h₁ h₂ =>
    rw [branchSizes_equiv h₁, branchSizes_equiv h₂]
    exact branchSizes_context_mono C Set.subset_union_left
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- Multiplicative separation `p , q` never refines a single atomic resource `r`. -/
theorem not_mul_leaf_bunchExt_leaf (p q r : α) :
    ¬ (Bunch.mul (.leaf p) (.leaf q) ⪰ .leaf r) := fun h ↦ by
  have hmem := branchSizes_subset_of_bunchExt h (Set.mem_singleton 1); simp [branchSizes] at hmem
/-- Supporting `p -* (q₁ * q₂)` at `.mulUnit` yields support for `q₁ * q₂` at `.leaf p`. -/
theorem bi_process_split {B : BunchAtomicBase α} {p q₁ q₂ : α}
    (h : (BIFormula.wand (.var p) (.mand (.var q₁) (.var q₂))).BaseSupports B .mulUnit) :
    (BIFormula.mand (.var q₁) (.var q₂)).BaseSupports B (.leaf p) := by
  rw [BIFormula.baseSupports_wand] at h
  exact (h B Set.Subset.rfl (.leaf p) (.taut p)).of_equiv (.mul_unit_left (.leaf p))
/-- Unmodified implication `p → q` in BI preserves its shared input resource `p`. -/
theorem bi_imp_preserves_arg (p q : α) :
    BIDeriv (.leaf (.imp (.var p) (.var q))) (.imp (.var p) (.and (.var p) (.var q))) := by
  let f : BIFormula α := .imp (.var p) (.var q)
  have hmp := BIDeriv.impL .hole (.var p) (.var q) (.id (.var p)) (.id (.var q))
  have hassoc := (BIDeriv.andR (.id (.var p)) hmp).of_equiv (BunchEquiv.add_assoc _ _ _).symm
  have hcont := BIDeriv.cont (.addLeft .hole (.leaf f)) (.leaf (.var p)) hassoc
  exact BIDeriv.impR (.var p) (.and (.var p) (.var q)) (hcont.of_equiv (BunchEquiv.add_comm _ _))
/-- Base-extension semantic counterpart of `bi_imp_preserves_arg`. -/
theorem bi_imp_preserves_arg_baseEntails (p q : α) :
    Bunch.BaseEntails (.leaf (.imp (.var p) (.var q)))
      (.imp (.var p) (.and (.var p) (.var q))) := (bi_imp_preserves_arg p q).baseEntails

private lemma branchSizes_fill_leaf_decomp (C : BunchContext α) (q : α) (T : Bunch α) {a : ℕ}
    (ha : a ∈ branchSizes (C.fill (.leaf q))) : a ∈ branchSizes (C.fill T) ∨
      ∃ m : ℕ, a = m + 1 ∧ ∀ t ∈ branchSizes T, m + t ∈ branchSizes (C.fill T) := by
  induction C generalizing a with
  | hole =>
    rcases Set.mem_singleton_iff.mp ha with rfl
    exact Or.inr ⟨0, rfl, fun t ht ↦ by simpa using ht⟩
  | addLeft _ _ ih =>
    rcases ha with haC | haΔ; swap; · exact Or.inl (Or.inr haΔ)
    rcases ih haC with hL | ⟨m, rfl, hm⟩
    exacts [Or.inl (Or.inl hL), Or.inr ⟨m, rfl, fun t ht ↦ Or.inl (hm t ht)⟩]
  | addRight _ _ ih =>
    rcases ha with haΓ | haC; · exact Or.inl (Or.inl haΓ)
    rcases ih haC with hL | ⟨m, rfl, hm⟩
    exacts [Or.inl (Or.inr hL), Or.inr ⟨m, rfl, fun t ht ↦ Or.inr (hm t ht)⟩]
  | mulLeft _ _ ih =>
    rcases ha with ⟨a₁, ha₁, b, hb, rfl⟩; rcases ih ha₁ with hL | ⟨m₁, rfl, hm₁⟩
    exacts [Or.inl ⟨a₁, hL, b, hb, rfl⟩,
      Or.inr ⟨m₁ + b, by omega, fun t ht ↦ ⟨m₁ + t, hm₁ t ht, b, hb, by omega⟩⟩]
  | mulRight _ _ ih =>
    rcases ha with ⟨g, hg, a₁, ha₁, rfl⟩; rcases ih ha₁ with hL | ⟨m₁, rfl, hm₁⟩
    exacts [Or.inl ⟨g, hg, a₁, hL, rfl⟩,
      Or.inr ⟨g + m₁, by omega, fun t ht ↦ ⟨g, hg, m₁ + t, hm₁ t ht, by omega⟩⟩]
private def biParityBase (p q : α) : BunchAtomicBase α :=
  {BunchAtomicRule.axiomRule (.leaf p) q,
   BunchAtomicRule.axiomRule (.mul (.leaf p) (.mul (.leaf q) (.leaf q))) p}
private lemma mem_branchSizes_three (p q : α) :
    (3 : ℕ) ∈ branchSizes (Bunch.mul (.leaf p) (.mul (.leaf q) (.leaf q))) :=
  ⟨1, Set.mem_singleton 1, 2, ⟨1, Set.mem_singleton 1, 1, Set.mem_singleton 1, rfl⟩, rfl⟩
private lemma biParityBase_exists_odd {p q : α} {P : Bunch α} {r : α}
    (h : BunchBaseDerives (biParityBase p q) P r) : ∃ k ∈ branchSizes P, k % 2 = 1 := by
  induction h with
  | taut _ => exact ⟨1, Set.mem_singleton 1, rfl⟩
  | @initial P' _ hmem | @rule P' _ _ hmem _ _ =>
    rcases hmem with h₁ | h₂
    · rw [show P' = .leaf p by simpa using congrArg BunchAtomicRule.ant h₁]
      exact ⟨1, Set.mem_singleton 1, rfl⟩
    · rw [show P' = .mul (.leaf p) (.mul (.leaf q) (.leaf q)) by
        simpa using congrArg BunchAtomicRule.ant h₂]
      exact ⟨3, mem_branchSizes_three p q, rfl⟩
  | weak C _ _ _ ih =>
    exact let ⟨k, hk, ho⟩ := ih; ⟨k, branchSizes_context_mono C Set.subset_union_left hk, ho⟩
  | cont C _ _ ih =>
    exact let ⟨k, hk, ho⟩ := ih
      ⟨k, branchSizes_context_mono C (Set.union_subset .rfl .rfl) hk, ho⟩
  | exch C _ heq ih =>
    exact let ⟨k, hk, ho⟩ := ih; ⟨k, branchSizes_context_mono C (branchSizes_equiv heq).le hk, ho⟩
  | @cut C T x _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, hk₁, hodd₁⟩; rcases ih₂ with ⟨k₂, hk₂, hodd₂⟩
    rcases branchSizes_fill_leaf_decomp C x T hk₂ with hmem | ⟨m, rfl, hm⟩
    exacts [⟨k₂, hmem, hodd₂⟩, ⟨m + k₁, hm k₁ hk₁, by omega⟩]
/-- Modifying implication `p -* q` consumes `p` and does not base-entail `p -* (p * q)`. -/
theorem not_bi_wand_preserves_arg_baseEntails (p q : α) :
    ¬ Bunch.BaseEntails (.leaf (.wand (.var p) (.var q)))
      (.wand (.var p) (.mand (.var p) (.var q))) := fun hent ↦ by
  let B₀ : BunchAtomicBase α := {BunchAtomicRule.axiomRule (.leaf p) q}
  have hB₀_wand : (Bunch.leaf (BIFormula.wand (.var p) (.var q))).BaseSupports B₀ .mulUnit := by
    rw [Bunch.baseSupports_leaf, BIFormula.baseSupports_wand]; intro X hX U hU
    exact (BunchBaseDerives.cut .hole U hU (.initial (hX (Set.mem_singleton _)))).of_equiv
      (BunchEquiv.mul_unit_left U).symm
  have hmand : (BIFormula.mand (.var p) (.var q)).BaseSupports B₀ (.leaf p) := by
    have hwand := (Bunch.baseEntails_iff _ _).mp hent B₀ .mulUnit hB₀_wand
    rw [BIFormula.baseSupports_wand] at hwand
    exact (hwand B₀ Set.Subset.rfl (.leaf p) (.taut p)).of_equiv (.mul_unit_left (.leaf p))
  let U : BunchContext α := .mulRight (.leaf q) .hole
  have hder : BunchBaseDerives (biParityBase p q) (.mul (.leaf q) (.leaf p)) p := by
    refine (BIFormula.baseSupports_mand B₀ (.leaf p) (.var p) (.var q)).mp hmand
      (biParityBase p q) (Set.singleton_subset_iff.mpr (Or.inl rfl)) U p
      fun Y hXY V ⟨Q₁, Q₂, hV, hQ₁, hQ₂⟩ ↦ ?_
    have hext : U.fill V ⪰ .mul Q₁ (.mul (.leaf q) Q₂) :=
      (BunchExt.context_mono (C := U) hV).congr_right
        (((BunchEquiv.mul_assoc _ _ _).symm.trans
          (BunchEquiv.mul_congr_left _ (.mul_comm _ _))).trans (BunchEquiv.mul_assoc _ _ _))
    have hr₂ := BunchBaseDerives.initial (hXY (Or.inr (Set.mem_singleton _)))
    exact .of_bunchExt hext <| .cut (.mulRight Q₁ (.mulRight (.leaf q) .hole)) Q₂ hQ₂
      (.cut (.mulLeft .hole (.mul (.leaf q) (.leaf q))) Q₁ hQ₁ hr₂)
  rcases biParityBase_exists_odd hder with ⟨k, hk, hodd⟩; simp [branchSizes] at hk; omega
/-- Modifying implication `p -* q` does not derive `p -* (p * q)` in `LBI`. -/
theorem not_biDeriv_wand_preserves_arg (p q : α) :
    ¬ BIDeriv (.leaf (.wand (.var p) (.var q))) (.wand (.var p) (.mand (.var p) (.var q))) :=
  fun h ↦ not_bi_wand_preserves_arg_baseEntails p q h.baseEntails

end Papers.arxiv_2402_09217
