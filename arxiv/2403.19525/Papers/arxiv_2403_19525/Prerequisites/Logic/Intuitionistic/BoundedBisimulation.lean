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

public import PaperLib.Logic.Intuitionistic.Disjunction
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Set
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite Rooted Kripke Posets and Ghilardi Bounded Bisimulations

Finite rooted intuitionistic Kripke posets (`IntFormula.RootedKripkePoset`), generated submodels,
substitution pullbacks, root-valuation updates, Aczel cone sums, frame-preserving equivalence and
variant relations (`IsEquivOn`, `KripkeIso`, `IsVariantOn`, `IsVariant`), finite rooted Kripke
completeness, Ghilardi's depth-bounded bisimulation (`BoundedBisim`) and sub-bisimulation
(`BoundedSubBisim`), finite signature invariants (`SigType`, `sig`), depth-bounded formula
preservation, finiteness of depth-bounded formulas up to provable bi-implication, and the
characterization of `≤_n`-downward-closed classes of finite rooted Kripke posets as model classes
of formulas of implication depth `≤ n` (for `1 ≤ n`, together with the sharp `n = 0`
characterization and empty-valuation counterexample).

## Main declarations

- `IntFormula.RootedKripkePoset`, `IntFormula.RootedKripkePoset.Forces`,
  `IntFormula.RootedKripkePoset.Valid`, `IntFormula.RootedKripkePoset.WeaklyValid`,
  `IntFormula.RootedKripkePoset.generated`,
  `IntFormula.RootedKripkePoset.card_generated_lt_of_ne_root`,
  `IntFormula.RootedKripkePoset.pullback`, `IntFormula.RootedKripkePoset.withRootVal`,
  `IntFormula.RootedKripkePoset.coneSum`: finite rooted intuitionistic Kripke posets and model
  constructions.
- `IntFormula.RootedKripkePoset.IsEquivOn`, `IntFormula.RootedKripkePoset.KripkeIso`,
  `IntFormula.RootedKripkePoset.IsVariantOn`, `IntFormula.RootedKripkePoset.IsVariant`,
  `IntFormula.RootedKripkePoset.withRootVal_isVariantOn`,
  `IntFormula.RootedKripkePoset.IsVariantOn.exists_withRootVal_iso`: order-isomorphic equivalence,
  isomorphism, and root-variant relations.
- `IntProvable.empty_iff_forall_rootedKripkePoset_valid`,
  `IntProvable.imp_iff_forall_rootedKripkePoset_valid`,
  `IntProvable.biimp_iff_forall_rootedKripkePoset_valid`: finite rooted Kripke completeness.
- `IntFormula.RootedKripkePoset.BoundedBisim`, `IntFormula.RootedKripkePoset.BoundedSubBisim`,
  `IntFormula.RootedKripkePoset.boundedBisim_iff_subBisim_and_subBisim`,
  `IntFormula.RootedKripkePoset.boundedSubBisim_generated_self`,
  `IntFormula.RootedKripkePoset.BoundedBisim.of_kripkeIso`: Ghilardi's depth-bounded bisimulation
  and sub-bisimulation hierarchy.
- `IntFormula.RootedKripkePoset.SigType`, `IntFormula.RootedKripkePoset.instFiniteSigType`,
  `IntFormula.RootedKripkePoset.sig`, `IntFormula.RootedKripkePoset.boundedBisim_iff_sig_eq`,
  `IntFormula.RootedKripkePoset.boundedSubBisim_zero_iff_sig_subset`,
  `IntFormula.RootedKripkePoset.boundedSubBisim_succ_iff_sig_subset`,
  `IntFormula.RootedKripkePoset.exists_finset_boundedBisim_reps`: finite signature invariants and
  finite representative extraction.
- `IntFormula.RootedKripkePoset.BoundedSubBisim.valid_of_impDepth_le`,
  `IntFormula.RootedKripkePoset.BoundedBisim.valid_iff_of_impDepth_le`: preservation and invariance
  of formulas of bounded implication depth.
- `IntFormula.RootedKripkePoset.IsStable`, `IntFormula.RootedKripkePoset.IsDownwardClosed`,
  `IntFormula.RootedKripkePoset.downwardClosure`,
  `IntFormula.RootedKripkePoset.exists_impDepth_le_and_mod_eq_iff`,
  `IntFormula.RootedKripkePoset.exists_impDepth_zero_and_mod_eq_iff`,
  `IntFormula.exists_not_valid_of_impDepth_eq_zero`,
  `IntFormula.RootedKripkePoset.not_exists_impDepth_zero_and_mod_eq_univ`,
  `IntFormula.exists_finset_biimp_of_impDepth_le`: stability, downward closure, `Mod(A)`
  characterization, `n = 0` sharpness, and finiteness of depth-bounded formulas modulo
  intuitionistic equivalence.
-/

@[expose] public section

universe u v w z

/-! ### Finite Rooted Intuitionistic Kripke Posets and Model Operations -/

namespace IntFormula

/-- A finite rooted intuitionistic Kripke poset over propositional variables `P : Type u`: a finite
partial order `World : Type v` with least element `root` and persistent valuation
`val : P → UpperSet World`. -/
structure RootedKripkePoset (P : Type u) : Type (max u (v + 1)) where
  /-- Underlying finite partially ordered type of worlds. -/
  World : Type v
  /-- Partial order structure on `World`. -/
  [partialOrder : PartialOrder World]
  /-- Finiteness of `World`. -/
  [finite : Finite World]
  /-- Least (root) world of the Kripke poset. -/
  root : World
  /-- Every world lies above `root`. -/
  root_le' : ∀ w : World, root ≤ w
  /-- Persistent atomic valuation assigning an upper set of worlds to each variable `p : P`. -/
  val : P → UpperSet World

attribute [instance] RootedKripkePoset.partialOrder RootedKripkePoset.finite

namespace RootedKripkePoset

section Basic
variable {P : Type u}

/-- The root world of `K` lies below every world `w : K.World`. -/
@[simp] theorem root_le (K : RootedKripkePoset.{u, v} P) (w : K.World) : K.root ≤ w :=
  K.root_le' w

/-- Every world distinct from `K.root` lies strictly above `K.root`. -/
theorem root_lt_of_ne (K : RootedKripkePoset.{u, v} P) {w : K.World} (hw : w ≠ K.root) :
    K.root < w :=
  lt_of_le_of_ne (K.root_le w) hw.symm

/-- No world above a non-root world equals `K.root`. -/
theorem ne_root_of_le (K : RootedKripkePoset.{u, v} P) {a b : K.World} (hab : a ≤ b)
    (ha : a ≠ K.root) : b ≠ K.root :=
  fun hb ↦ ha (le_antisymm (hb ▸ hab) (K.root_le a))

/-- Intuitionistic Kripke forcing at world `w` in `K`. -/
def Forces (K : RootedKripkePoset.{u, v} P) (w : K.World) (φ : IntFormula P) : Prop :=
  IntFormula.Forces K.val w φ

/-- Definitional unfolding of `RootedKripkePoset.Forces`. -/
lemma forces_def (K : RootedKripkePoset.{u, v} P) (w : K.World) (φ : IntFormula P) :
    K.Forces w φ = IntFormula.Forces K.val w φ := rfl

/-- Atomic forcing clause in `K`: `w` forces `var p` iff `w ∈ K.val p`. -/
@[simp, grind =] lemma forces_var (K : RootedKripkePoset.{u, v} P) (w : K.World) (p : P) :
    K.Forces w (.var p) ↔ w ∈ K.val p := Iff.rfl

/-- Falsum `bot` is never forced in `K`. -/
@[simp] lemma forces_bot (K : RootedKripkePoset.{u, v} P) (w : K.World) : ¬ K.Forces w .bot := id

/-- Conjunction forcing clause in `K`. -/
@[simp, grind =] lemma forces_and (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (φ ψ : IntFormula P) : K.Forces w (φ.and ψ) ↔ K.Forces w φ ∧ K.Forces w ψ := Iff.rfl

/-- Disjunction forcing clause in `K`. -/
@[simp, grind =] lemma forces_or (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (φ ψ : IntFormula P) : K.Forces w (φ.or ψ) ↔ K.Forces w φ ∨ K.Forces w ψ := Iff.rfl

/-- Implication forcing clause in `K`. -/
@[simp, grind =] lemma forces_imp (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (φ ψ : IntFormula P) :
    K.Forces w (φ.imp ψ) ↔ ∀ ⦃u : K.World⦄, w ≤ u → K.Forces u φ → K.Forces u ψ := Iff.rfl

/-- Verum `IntFormula.top` is forced at every world of `K`. -/
@[simp] theorem forces_top (K : RootedKripkePoset.{u, v} P) (w : K.World) : K.Forces w .top :=
  IntFormula.forces_top K.val w

/-- Negation forcing clause in `K`. -/
@[simp, grind =] theorem forces_neg (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (φ : IntFormula P) : K.Forces w φ.neg ↔ ∀ ⦃u : K.World⦄, w ≤ u → ¬ K.Forces u φ :=
  IntFormula.forces_neg K.val w φ

/-- Bi-implication forcing clause in `K`. -/
@[simp, grind =] theorem forces_biimp (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (φ ψ : IntFormula P) :
    K.Forces w (φ.biimp ψ) ↔ ∀ ⦃u : K.World⦄, w ≤ u → (K.Forces u φ ↔ K.Forces u ψ) :=
  IntFormula.forces_biimp K.val w φ ψ

/-- Persistence (heredity) of forcing in `K`. -/
theorem Forces.mono {K : RootedKripkePoset.{u, v} P} {w u : K.World} {φ : IntFormula P}
    (hwu : w ≤ u) (h : K.Forces w φ) : K.Forces u φ := IntFormula.Forces.mono hwu h

/-- Global validity of `φ` in `K`: every world of `K` forces `φ`. -/
def Valid (K : RootedKripkePoset.{u, v} P) (φ : IntFormula P) : Prop :=
  IntFormula.ValidInKripke K.val φ

/-- Definitional unfolding of `RootedKripkePoset.Valid`. -/
lemma valid_def (K : RootedKripkePoset.{u, v} P) (φ : IntFormula P) :
    K.Valid φ = IntFormula.ValidInKripke K.val φ := rfl

/-- On a rooted Kripke poset `K`, global validity of `φ` coincides with forcing at `K.root`. -/
@[simp, grind =] theorem valid_iff_forces_root (K : RootedKripkePoset.{u, v} P)
    (φ : IntFormula P) : K.Valid φ ↔ K.Forces K.root φ :=
  ⟨fun h ↦ h K.root, fun h w ↦ h.mono (K.root_le w)⟩

/-- Validity of `φ` in `K` gives forcing at every world `w : K.World`. -/
theorem Valid.forces {K : RootedKripkePoset.{u, v} P} {φ : IntFormula P}
    (h : K.Valid φ) (w : K.World) : K.Forces w φ := h w

/-- Weak validity of `φ` in `K` ($K \Vdash^- \varphi$): every non-root world forces `φ`. -/
def WeaklyValid (K : RootedKripkePoset.{u, v} P) (φ : IntFormula P) : Prop :=
  ∀ w : K.World, w ≠ K.root → K.Forces w φ

/-- Definitional unfolding of `RootedKripkePoset.WeaklyValid`. -/
lemma weaklyValid_def (K : RootedKripkePoset.{u, v} P) (φ : IntFormula P) :
    K.WeaklyValid φ = ∀ w : K.World, w ≠ K.root → K.Forces w φ := rfl

/-- Characterization of `RootedKripkePoset.WeaklyValid`. -/
@[grind =] theorem weaklyValid_iff {K : RootedKripkePoset.{u, v} P} {φ : IntFormula P} :
    K.WeaklyValid φ ↔ ∀ w : K.World, w ≠ K.root → K.Forces w φ := Iff.rfl

/-- Global validity implies weak validity. -/
theorem Valid.weaklyValid {K : RootedKripkePoset.{u, v} P} {φ : IntFormula P}
    (h : K.Valid φ) : K.WeaklyValid φ := fun w _ ↦ h w

/-- Generated submodel of `K` rooted at `w : K.World`, carried by `Set.Ici w`. -/
def generated (K : RootedKripkePoset.{u, v} P) (w : K.World) : RootedKripkePoset.{u, v} P where
  World := Set.Ici w
  root := ⟨w, le_rfl⟩
  root_le' u := u.2
  val p := UpperSet.comap ⟨Subtype.val, Subtype.mono_coe _⟩ (K.val p)

/-- Underlying world of `(K.generated w).root` is `w`. -/
@[simp, grind =] lemma generated_root_val (K : RootedKripkePoset.{u, v} P) (w : K.World) :
    (K.generated w).root.1 = w := rfl

/-- Atomic valuation on `K.generated w` is the restriction of `K.val`. -/
@[simp, grind =] lemma mem_generated_val_iff (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (u : (K.generated w).World) (p : P) : u ∈ (K.generated w).val p ↔ u.1 ∈ K.val p := Iff.rfl

/-- Forcing in `K.generated w` coincides with forcing in `K`. -/
@[simp, grind =] theorem forces_generated_iff (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (u : (K.generated w).World) (φ : IntFormula P) :
    (K.generated w).Forces u φ ↔ K.Forces u.1 φ :=
  IntFormula.forces_subtype_Ici_iff K.val w u φ

/-- Validity of `φ` in `K.generated w` coincides with forcing `φ` at `w` in `K`. -/
@[grind =] theorem valid_generated_iff (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (φ : IntFormula P) : (K.generated w).Valid φ ↔ K.Forces w φ := by
  rw [valid_iff_forces_root, forces_generated_iff, generated_root_val]

/-- Weak validity of `φ` in `K` holds iff `φ` is valid in every proper generated submodel. -/
theorem weaklyValid_iff_forall_valid_generated (K : RootedKripkePoset.{u, v} P)
    (φ : IntFormula P) :
    K.WeaklyValid φ ↔ ∀ w : K.World, w ≠ K.root → (K.generated w).Valid φ := by
  simp [weaklyValid_iff]

/-- Every proper generated submodel `K.generated w` (`w ≠ K.root`) has strictly fewer worlds than
`K`. -/
theorem card_generated_lt_of_ne_root (K : RootedKripkePoset.{u, v} P) {w : K.World}
    (hw : w ≠ K.root) : Nat.card (K.generated w).World < Nat.card K.World := by
  classical
  have := Fintype.ofFinite K.World
  have := Fintype.ofFinite (K.generated w).World
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := K.root) ?_
  rintro ⟨u, hu⟩
  exact hw (le_antisymm (hu ▸ u.2) (K.root_le w))

/-- Substitution pullback $\sigma^*(K)$: same frame and root as `K`, with valuation
`p ↦ forcingUpperSet K.val (σ p)`. -/
def pullback (K : RootedKripkePoset.{u, v} P) (σ : P → IntFormula P) :
    RootedKripkePoset.{u, v} P where
  World := K.World
  partialOrder := K.partialOrder
  finite := K.finite
  root := K.root
  root_le' := K.root_le'
  val p := IntFormula.forcingUpperSet K.val (σ p)

/-- Atomic membership in `(K.pullback σ).val p` is forcing `σ p` in `K`. -/
@[simp, grind =] lemma mem_pullback_val_iff (K : RootedKripkePoset.{u, v} P)
    (σ : P → IntFormula P) (w : K.World) (p : P) :
    w ∈ (K.pullback σ).val p ↔ K.Forces w (σ p) := Iff.rfl

/-- Forcing `φ` in `K.pullback σ` coincides with forcing `φ.bind σ` in `K`. -/
@[simp, grind =] theorem forces_pullback_iff (K : RootedKripkePoset.{u, v} P)
    (σ : P → IntFormula P) (w : K.World) (φ : IntFormula P) :
    (K.pullback σ).Forces w φ ↔ K.Forces w (φ.bind σ) :=
  (IntFormula.forces_bind σ K.val w φ).symm

/-- Validity of `φ` in `K.pullback σ` coincides with validity of `φ.bind σ` in `K`. -/
@[grind =] theorem valid_pullback_iff (K : RootedKripkePoset.{u, v} P)
    (σ : P → IntFormula P) (φ : IntFormula P) :
    (K.pullback σ).Valid φ ↔ K.Valid (φ.bind σ) := by
  rw [valid_iff_forces_root, valid_iff_forces_root]; exact forces_pullback_iff K σ K.root φ

/-- Weak validity of `φ` in `K.pullback σ` coincides with weak validity of `φ.bind σ` in `K`. -/
@[simp, grind =] theorem weaklyValid_pullback_iff (K : RootedKripkePoset.{u, v} P)
    (σ : P → IntFormula P) (φ : IntFormula P) :
    (K.pullback σ).WeaklyValid φ ↔ K.WeaklyValid (φ.bind σ) :=
  forall_congr' fun w ↦ imp_congr_right fun _ ↦ forces_pullback_iff K σ w φ

/-- Generated submodels commute strictly with substitution pullback. -/
theorem generated_pullback_eq (K : RootedKripkePoset.{u, v} P) (σ : P → IntFormula P)
    (w : K.World) : (K.pullback σ).generated w = (K.generated w).pullback σ := by
  dsimp [generated, pullback]
  congr 1; funext p; ext u
  exact (IntFormula.forces_subtype_Ici_iff K.val w u (σ p)).symm

/-- Root-valuation update of `K`: keeps the same frame, root, and valuation on all non-root worlds,
and sets the root valuation to `S` provided every `p ∈ S` already holds at every non-root world. -/
def withRootVal (K : RootedKripkePoset.{u, v} P) (S : Set P)
    (hS : ∀ p ∈ S, ∀ w : K.World, w ≠ K.root → w ∈ K.val p) : RootedKripkePoset.{u, v} P where
  World := K.World
  partialOrder := K.partialOrder
  finite := K.finite
  root := K.root
  root_le' := K.root_le'
  val p :=
    { carrier := {w : K.World | (w = K.root ∧ p ∈ S) ∨ (w ≠ K.root ∧ w ∈ K.val p)}
      upper' := fun a b hab ha ↦ by
        rcases ha with ⟨rfl, hp⟩ | ⟨ha, hval⟩
        · by_cases hb : b = K.root
          · exact Or.inl ⟨hb, hp⟩
          · exact Or.inr ⟨hb, hS p hp b hb⟩
        · exact Or.inr ⟨K.ne_root_of_le hab ha, (K.val p).upper hab hval⟩ }

/-- Atomic membership at the root of `K.withRootVal S hS` is membership in `S`. -/
@[simp, grind =] theorem root_mem_withRootVal_iff (K : RootedKripkePoset.{u, v} P) (S : Set P)
    (hS : ∀ p ∈ S, ∀ w : K.World, w ≠ K.root → w ∈ K.val p) (p : P) :
    (K.withRootVal S hS).root ∈ (K.withRootVal S hS).val p ↔ p ∈ S := by
  change (K.root = K.root ∧ p ∈ S) ∨ (K.root ≠ K.root ∧ K.root ∈ K.val p) ↔ p ∈ S
  simp

/-- Atomic membership at any non-root world of `K.withRootVal S hS` agrees with `K`. -/
@[simp, grind =] theorem mem_withRootVal_iff_of_ne (K : RootedKripkePoset.{u, v} P) (S : Set P)
    (hS : ∀ p ∈ S, ∀ w : K.World, w ≠ K.root → w ∈ K.val p) {w : K.World} (hw : w ≠ K.root)
    (p : P) : (w : (K.withRootVal S hS).World) ∈ (K.withRootVal S hS).val p ↔ w ∈ K.val p := by
  change (w = K.root ∧ p ∈ S) ∨ (w ≠ K.root ∧ w ∈ K.val p) ↔ w ∈ K.val p
  simp [hw]

/-- Proper generated submodels of `K.withRootVal S hS` coincide strictly with those of `K`. -/
theorem generated_withRootVal_eq_of_ne (K : RootedKripkePoset.{u, v} P) (S : Set P)
    (hS : ∀ p ∈ S, ∀ w : K.World, w ≠ K.root → w ∈ K.val p) {w : K.World} (hw : w ≠ K.root) :
    (K.withRootVal S hS).generated w = K.generated w := by
  dsimp [generated, withRootVal]
  congr 1; funext p; ext u
  have hu : u.1 ≠ K.root := K.ne_root_of_le u.2 hw
  change (u.1 = K.root ∧ p ∈ S) ∨ (u.1 ≠ K.root ∧ u.1 ∈ K.val p) ↔ u.1 ∈ K.val p
  simp [hu]

/-- Forcing at any non-root world of `K.withRootVal S hS` coincides with forcing in `K`. -/
@[simp, grind =] theorem forces_withRootVal_iff_of_ne (K : RootedKripkePoset.{u, v} P) (S : Set P)
    (hS : ∀ p ∈ S, ∀ w : K.World, w ≠ K.root → w ∈ K.val p) {w : K.World} (hw : w ≠ K.root)
    (φ : IntFormula P) : (K.withRootVal S hS).Forces w φ ↔ K.Forces w φ := by
  rw [← valid_generated_iff (K.withRootVal S hS) w φ, generated_withRootVal_eq_of_ne K S hS hw,
    valid_generated_iff]

/-- Weak validity in `K.withRootVal S hS` coincides with weak validity in `K`. -/
@[simp, grind =] theorem weaklyValid_withRootVal_iff (K : RootedKripkePoset.{u, v} P) (S : Set P)
    (hS : ∀ p ∈ S, ∀ w : K.World, w ≠ K.root → w ∈ K.val p) (φ : IntFormula P) :
    (K.withRootVal S hS).WeaklyValid φ ↔ K.WeaklyValid φ :=
  forall_congr' fun _ ↦ imp_congr_right fun hw ↦ forces_withRootVal_iff_of_ne K S hS hw φ

/-- Aczel cone sum $\sum_{i \in \iota} M_i$ of a finite family of finite rooted Kripke posets,
carried by `Order.AczelCone (fun i ↦ (M i).World)` with empty valuation at the fresh root. -/
def coneSum {ι : Type v} [Finite ι] (M : ι → RootedKripkePoset.{u, v} P) :
    RootedKripkePoset.{u, v} P where
  World := Order.AczelCone (fun i ↦ (M i).World)
  finite := inferInstanceAs (Finite (Option (Σ i, (M i).World)))
  root := Order.AczelCone.root
  root_le' := Order.AczelCone.root_le
  val p :=
    { carrier := {x | match x with
        | ⊥ => False
        | (⟨i, w⟩ : Σ i, (M i).World) => w ∈ (M i).val p}
      upper' := fun a b hab ha ↦ by
        induction a using WithBot.recBotCoe with
        | bot => exact ha.elim
        | coe a =>
          rcases a with ⟨i, w⟩
          induction b using WithBot.recBotCoe with
          | bot => exact (WithBot.not_coe_le_bot _ hab).elim
          | coe b =>
            rcases b with ⟨j, u⟩
            rcases Order.AczelCone.inl_le_inl_iff_exists.mp hab with ⟨rfl, hwu⟩
            exact ((M i).val p).upper hwu ha }

/-- No propositional variable holds at the fresh root of `RootedKripkePoset.coneSum M`. -/
@[simp] theorem not_root_mem_coneSum_val {ι : Type v} [Finite ι]
    (M : ι → RootedKripkePoset.{u, v} P) (p : P) :
    (coneSum M).root ∉ (coneSum M).val p := id

/-- Membership of a summand world `Order.AczelCone.inl i w` in `(coneSum M).val p` agrees with
`(M i).val p`. -/
@[simp, grind =] theorem inl_mem_coneSum_val_iff {ι : Type v} [Finite ι]
    (M : ι → RootedKripkePoset.{u, v} P) (i : ι) (w : (M i).World) (p : P) :
    (Order.AczelCone.inl (W := fun j ↦ (M j).World) i w : (coneSum M).World) ∈
      (coneSum M).val p ↔ w ∈ (M i).val p := Iff.rfl

/-- Forcing at a summand world `Order.AczelCone.inl i w` of `coneSum M` coincides with forcing at
`w` in `M i`. -/
@[simp, grind =] theorem forces_coneSum_inl_iff {ι : Type v} [Finite ι]
    (M : ι → RootedKripkePoset.{u, v} P) (i : ι) (w : (M i).World) (φ : IntFormula P) :
    (coneSum M).Forces (Order.AczelCone.inl (W := fun j ↦ (M j).World) i w) φ ↔
      (M i).Forces w φ := by
  let f := Order.AczelCone.inlPseudoEpimorphism (W := fun j ↦ (M j).World) i
  have h := IntFormula.forces_comap_iff f (coneSum M).val w φ
  have hval : (fun p ↦ UpperSet.comap
      (f : (M i).World →o Order.AczelCone (fun j ↦ (M j).World)) ((coneSum M).val p)) =
      (M i).val := by funext p; ext u; rfl
  exact (hval ▸ h).symm

/-- Validity in the submodel of `coneSum M` generated by `Order.AczelCone.inl i w` coincides with
forcing at `w` in `M i`. -/
@[grind =] theorem valid_coneSum_generated_inl_iff {ι : Type v} [Finite ι]
    (M : ι → RootedKripkePoset.{u, v} P) (i : ι) (w : (M i).World) (φ : IntFormula P) :
    ((coneSum M).generated
        (Order.AczelCone.inl (W := fun j ↦ (M j).World) i w : (coneSum M).World)).Valid φ ↔
      (M i).Forces w φ :=
  (valid_generated_iff (coneSum M)
      (Order.AczelCone.inl (W := fun j ↦ (M j).World) i w) φ).trans
    (forces_coneSum_inl_iff M i w φ)

/-- Weak validity of `φ` in `coneSum M` holds iff `φ` is valid in every summand `M i`. -/
theorem coneSum_weaklyValid_iff {ι : Type v} [Finite ι] (M : ι → RootedKripkePoset.{u, v} P)
    (φ : IntFormula P) : (coneSum M).WeaklyValid φ ↔ ∀ i : ι, (M i).Valid φ := by
  refine ⟨fun h i ↦ (valid_iff_forces_root (M i) φ).mpr ?_, fun h x hx ↦ ?_⟩
  · have hne : Order.AczelCone.inl (W := fun j ↦ (M j).World) i (M i).root ≠
        Order.AczelCone.root :=
      Order.AczelCone.inl_ne_root (W := fun j ↦ (M j).World) i (M i).root
    exact (forces_coneSum_inl_iff M i (M i).root φ).mp (h _ hne)
  · induction x using WithBot.recBotCoe with
    | bot => exact (hx rfl).elim
    | coe a =>
      rcases a with ⟨i, w⟩
      exact (forces_coneSum_inl_iff M i w φ).mpr (h i w)

end Basic

/-! ### Order-Isomorphic Equivalence, Kripke Isomorphism, and Root Variants -/

section EquivalenceAndVariants
variable {P : Type u}

/-- Any order isomorphism between the world posets of two rooted Kripke posets sends the root to
the root. -/
theorem orderIso_map_root {K₁ : RootedKripkePoset.{u, v} P} {K₂ : RootedKripkePoset.{u, w} P}
    (e : K₁.World ≃o K₂.World) : e K₁.root = K₂.root := by
  apply le_antisymm
  · calc
      e K₁.root ≤ e (e.symm K₂.root) := e.monotone (K₁.root_le _)
      _ = K₂.root := e.apply_symm_apply K₂.root
  · exact K₂.root_le (e K₁.root)

/-- Two rooted Kripke posets `K₁` and `K₂` are `X`-equivalent (`IsEquivOn X K₁ K₂`) if there is an
order isomorphism between their frames preserving atomic valuations for all variables `p ∈ X`. -/
def IsEquivOn (X : Set P) (K₁ : RootedKripkePoset.{u, v} P)
    (K₂ : RootedKripkePoset.{u, w} P) : Prop :=
  ∃ e : K₁.World ≃o K₂.World, ∀ (w : K₁.World) (p : P), p ∈ X → (w ∈ K₁.val p ↔ e w ∈ K₂.val p)

/-- Definitional unfolding of `RootedKripkePoset.IsEquivOn`. -/
lemma isEquivOn_def (X : Set P) (K₁ : RootedKripkePoset.{u, v} P)
    (K₂ : RootedKripkePoset.{u, w} P) :
    IsEquivOn X K₁ K₂ =
      ∃ e : K₁.World ≃o K₂.World,
        ∀ (w : K₁.World) (p : P), p ∈ X → (w ∈ K₁.val p ↔ e w ∈ K₂.val p) := rfl

/-- Reflexivity of `RootedKripkePoset.IsEquivOn X`. -/
theorem IsEquivOn.refl (X : Set P) (K : RootedKripkePoset.{u, v} P) : K.IsEquivOn X K :=
  ⟨OrderIso.refl K.World, fun _ _ _ ↦ Iff.rfl⟩

/-- Symmetry of `RootedKripkePoset.IsEquivOn X`. -/
theorem IsEquivOn.symm {X : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.IsEquivOn X K₂) : K₂.IsEquivOn X K₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun w p hp ↦ ?_⟩
  simpa only [e.apply_symm_apply] using (he (e.symm w) p hp).symm

/-- Transitivity of `RootedKripkePoset.IsEquivOn X`. -/
theorem IsEquivOn.trans {X : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} {K₃ : RootedKripkePoset.{u, z} P}
    (h₁₂ : K₁.IsEquivOn X K₂) (h₂₃ : K₂.IsEquivOn X K₃) : K₁.IsEquivOn X K₃ := by
  rcases h₁₂ with ⟨e₁, he₁⟩; rcases h₂₃ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun w p hp ↦ (he₁ w p hp).trans (he₂ (e₁ w) p hp)⟩

/-- Isomorphism of rooted Kripke posets (`IsEquivOn Set.univ`): an order isomorphism preserving
the valuation of every propositional variable. -/
def KripkeIso (K₁ : RootedKripkePoset.{u, v} P) (K₂ : RootedKripkePoset.{u, w} P) : Prop :=
  IsEquivOn Set.univ K₁ K₂

/-- Definitional unfolding of `RootedKripkePoset.KripkeIso`. -/
lemma kripkeIso_def (K₁ : RootedKripkePoset.{u, v} P) (K₂ : RootedKripkePoset.{u, w} P) :
    K₁.KripkeIso K₂ = IsEquivOn Set.univ K₁ K₂ := rfl

/-- Characterization of `RootedKripkePoset.KripkeIso`. -/
@[grind =] theorem kripkeIso_iff {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} :
    K₁.KripkeIso K₂ ↔
      ∃ e : K₁.World ≃o K₂.World, ∀ (w : K₁.World) (p : P), w ∈ K₁.val p ↔ e w ∈ K₂.val p := by
  simp [kripkeIso_def, isEquivOn_def]

/-- Reflexivity of `RootedKripkePoset.KripkeIso`. -/
theorem KripkeIso.refl (K : RootedKripkePoset.{u, v} P) : K.KripkeIso K :=
  IsEquivOn.refl Set.univ K

/-- Symmetry of `RootedKripkePoset.KripkeIso`. -/
theorem KripkeIso.symm {K₁ : RootedKripkePoset.{u, v} P} {K₂ : RootedKripkePoset.{u, w} P}
    (h : K₁.KripkeIso K₂) : K₂.KripkeIso K₁ := IsEquivOn.symm h

/-- Transitivity of `RootedKripkePoset.KripkeIso`. -/
theorem KripkeIso.trans {K₁ : RootedKripkePoset.{u, v} P} {K₂ : RootedKripkePoset.{u, w} P}
    {K₃ : RootedKripkePoset.{u, z} P} (h₁₂ : K₁.KripkeIso K₂) (h₂₃ : K₂.KripkeIso K₃) :
    K₁.KripkeIso K₃ := IsEquivOn.trans h₁₂ h₂₃

/-- Isomorphic rooted Kripke posets validate the exact same intuitionistic formulas. -/
theorem KripkeIso.valid_iff {K₁ : RootedKripkePoset.{u, v} P} {K₂ : RootedKripkePoset.{u, w} P}
    (h : K₁.KripkeIso K₂) (φ : IntFormula P) : K₁.Valid φ ↔ K₂.Valid φ := by
  rcases kripkeIso_iff.mp h with ⟨e, he⟩
  have hval : (fun p ↦ UpperSet.comap (e : K₁.World →o K₂.World) (K₂.val p)) = K₁.val := by
    funext p; ext u; exact (he u p).symm
  rw [valid_iff_forces_root, valid_iff_forces_root, ← orderIso_map_root e]
  have hf := IntFormula.forces_comap_iff e K₂.val K₁.root φ
  rw [hval] at hf; exact hf

/-- Isomorphic rooted Kripke posets weakly validate the exact same intuitionistic formulas. -/
theorem KripkeIso.weaklyValid_iff {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.KripkeIso K₂) (φ : IntFormula P) :
    K₁.WeaklyValid φ ↔ K₂.WeaklyValid φ := by
  rcases kripkeIso_iff.mp h with ⟨e, he⟩
  have hval : (fun p ↦ UpperSet.comap (e : K₁.World →o K₂.World) (K₂.val p)) = K₁.val := by
    funext p; ext u; exact (he u p).symm
  have hforce : ∀ u : K₁.World, K₁.Forces u φ ↔ K₂.Forces (e u) φ := fun u ↦ by
    have hf := IntFormula.forces_comap_iff e K₂.val u φ; rw [hval] at hf; exact hf
  refine ⟨fun hw u hu ↦ ?_, fun hw u hu ↦ ?_⟩
  · have hne : e.symm u ≠ K₁.root := fun heq ↦
      hu (by rw [← e.apply_symm_apply u, heq, orderIso_map_root e])
    simpa only [e.apply_symm_apply] using (hforce (e.symm u)).mp (hw (e.symm u) hne)
  · have hne : e u ≠ K₂.root := fun heq ↦
      hu (e.injective (heq.trans (orderIso_map_root e).symm))
    exact (hforce u).mpr (hw (e u) hne)

/-- `K.generated K.root` is Kripke-isomorphic to `K`. -/
theorem generated_root_kripkeIso (K : RootedKripkePoset.{u, v} P) :
    (K.generated K.root).KripkeIso K :=
  kripkeIso_iff.mpr
    ⟨⟨⟨Subtype.val, fun w ↦ ⟨w, K.root_le w⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩,
      fun _ _ ↦ Iff.rfl⟩

/-- Iterated generated submodels satisfy `(K.generated w).generated u ≃ K.generated u.1`. -/
theorem generated_generated_kripkeIso (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (u : (K.generated w).World) : ((K.generated w).generated u).KripkeIso (K.generated u.1) :=
  kripkeIso_iff.mpr
    ⟨⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, u.2.trans y.2⟩, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Iff.rfl⟩, fun _ _ ↦ Iff.rfl⟩

/-- The submodel of `coneSum M` generated by `Order.AczelCone.inl i w` is Kripke-isomorphic to
`(M i).generated w`. -/
theorem generated_coneSum_inl_kripkeIso {ι : Type v} [Finite ι]
    (M : ι → RootedKripkePoset.{u, v} P) (i : ι) (w : (M i).World) :
    ((coneSum M).generated
        (Order.AczelCone.inl (W := fun j ↦ (M j).World) i w : (coneSum M).World)).KripkeIso
      ((M i).generated w) := by
  apply KripkeIso.symm
  rw [kripkeIso_iff]
  let invF : Set.Ici w → Set.Ici (Order.AczelCone.inl (W := fun j ↦ (M j).World) i w) :=
    fun y ↦ ⟨Order.AczelCone.inl i y.1, Order.AczelCone.inl_le_inl_iff.mpr y.2⟩
  have hbij : Function.Bijective invF := by
    refine ⟨fun a b h ↦ Subtype.ext (Order.AczelCone.inl_injective i (congrArg Subtype.val h)),
      fun ⟨x, hx⟩ ↦ ?_⟩
    induction x using WithBot.recBotCoe with
    | bot => exact (WithBot.not_coe_le_bot _ hx).elim
    | coe a =>
      rcases a with ⟨j, u⟩
      rcases Order.AczelCone.inl_le_inl_iff_exists.mp hx with ⟨rfl, hwu⟩
      exact ⟨⟨u, hwu⟩, rfl⟩
  let e : Set.Ici w ≃o Set.Ici (Order.AczelCone.inl (W := fun j ↦ (M j).World) i w) :=
    OrderIso.ofRelIsoLT
      { toEquiv := Equiv.ofBijective invF hbij
        map_rel_iff' := fun {a b} ↦ by
          change (Order.AczelCone.inl (W := fun j ↦ (M j).World) i a.1 <
            Order.AczelCone.inl i b.1) ↔ a.1 < b.1
          simp only [lt_iff_le_not_ge, Order.AczelCone.inl_le_inl_iff] }
  refine ⟨e, fun y p ↦ ?_⟩
  change y.1 ∈ (M i).val p ↔
    Order.AczelCone.inl (W := fun j ↦ (M j).World) i y.1 ∈ (coneSum M).val p
  rfl

/-- `K₁` is an `X`-variant of `K₂` (`IsVariantOn X K₁ K₂`) if there is an order isomorphism
between their frames that preserves all valuations at non-root worlds and preserves the root
valuation for every variable `p ∈ X`. -/
def IsVariantOn (X : Set P) (K₁ : RootedKripkePoset.{u, v} P)
    (K₂ : RootedKripkePoset.{u, w} P) : Prop :=
  ∃ e : K₁.World ≃o K₂.World,
    (∀ w : K₁.World, w ≠ K₁.root → ∀ p : P, w ∈ K₁.val p ↔ e w ∈ K₂.val p) ∧
    (∀ p ∈ X, K₁.root ∈ K₁.val p ↔ K₂.root ∈ K₂.val p)

/-- Definitional unfolding of `RootedKripkePoset.IsVariantOn`. -/
lemma isVariantOn_def (X : Set P) (K₁ : RootedKripkePoset.{u, v} P)
    (K₂ : RootedKripkePoset.{u, w} P) :
    IsVariantOn X K₁ K₂ =
      ∃ e : K₁.World ≃o K₂.World,
        (∀ w : K₁.World, w ≠ K₁.root → ∀ p : P, w ∈ K₁.val p ↔ e w ∈ K₂.val p) ∧
        (∀ p ∈ X, K₁.root ∈ K₁.val p ↔ K₂.root ∈ K₂.val p) := rfl

/-- An `∅`-variant of `K₂` (agreeing on the frame and all non-root worlds, with arbitrary root
valuation). -/
def IsVariant (K₁ : RootedKripkePoset.{u, v} P) (K₂ : RootedKripkePoset.{u, w} P) : Prop :=
  IsVariantOn ∅ K₁ K₂

/-- Definitional unfolding of `RootedKripkePoset.IsVariant`. -/
lemma isVariant_def (K₁ : RootedKripkePoset.{u, v} P) (K₂ : RootedKripkePoset.{u, w} P) :
    IsVariant K₁ K₂ = IsVariantOn ∅ K₁ K₂ := rfl

/-- Reflexivity of `RootedKripkePoset.IsVariantOn X`. -/
theorem IsVariantOn.refl (X : Set P) (K : RootedKripkePoset.{u, v} P) : K.IsVariantOn X K :=
  ⟨OrderIso.refl K.World, fun _ _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- Symmetry of `RootedKripkePoset.IsVariantOn X`. -/
theorem IsVariantOn.symm {X : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.IsVariantOn X K₂) : K₂.IsVariantOn X K₁ := by
  rcases h with ⟨e, hne, hroot⟩
  refine ⟨e.symm, fun w hw p ↦ ?_, fun p hp ↦ (hroot p hp).symm⟩
  have hne' : e.symm w ≠ K₁.root := fun heq ↦
    hw (by rw [← e.apply_symm_apply w, heq, orderIso_map_root e])
  simpa only [e.apply_symm_apply] using (hne (e.symm w) hne' p).symm

/-- Transitivity of `RootedKripkePoset.IsVariantOn X`. -/
theorem IsVariantOn.trans {X : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} {K₃ : RootedKripkePoset.{u, z} P}
    (h₁₂ : K₁.IsVariantOn X K₂) (h₂₃ : K₂.IsVariantOn X K₃) : K₁.IsVariantOn X K₃ := by
  rcases h₁₂ with ⟨e₁, hne₁, hroot₁⟩; rcases h₂₃ with ⟨e₂, hne₂, hroot₂⟩
  refine ⟨e₁.trans e₂, fun w hw p ↦ ?_, fun p hp ↦ (hroot₁ p hp).trans (hroot₂ p hp)⟩
  have hne2 : e₁ w ≠ K₂.root := fun heq ↦
    hw (e₁.injective (heq.trans (orderIso_map_root e₁).symm))
  exact (hne₁ w hw p).trans (hne₂ (e₁ w) hne2 p)

/-- Antitonicity of `IsVariantOn` in the preserved variable set `X`. -/
theorem IsVariantOn.mono {X Y : Set P} (hsub : Y ⊆ X) {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.IsVariantOn X K₂) : K₁.IsVariantOn Y K₂ := by
  rcases h with ⟨e, hne, hroot⟩
  exact ⟨e, hne, fun p hp ↦ hroot p (hsub hp)⟩

/-- Every `X`-variant relation implies `X`-equivalence. -/
theorem IsVariantOn.isEquivOn {X : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.IsVariantOn X K₂) : K₁.IsEquivOn X K₂ := by
  rcases h with ⟨e, hne, hroot⟩
  refine ⟨e, fun w p hp ↦ ?_⟩
  by_cases hw : w = K₁.root
  · subst hw; rw [orderIso_map_root e]; exact hroot p hp
  · exact hne w hw p

/-- Updating `K`'s root valuation to `S` yields an `X`-variant whenever `S` agrees with `K.root`
on `X`. -/
theorem withRootVal_isVariantOn (K : RootedKripkePoset.{u, v} P) {X : Set P} (S : Set P)
    (hS : ∀ p ∈ S, ∀ w : K.World, w ≠ K.root → w ∈ K.val p)
    (hX : ∀ p ∈ X, p ∈ S ↔ K.root ∈ K.val p) :
    K.IsVariantOn X (K.withRootVal S hS) :=
  ⟨OrderIso.refl K.World,
    fun _ hw p ↦ (mem_withRootVal_iff_of_ne K S hS hw p).symm,
    fun p hp ↦ (hX p hp).symm.trans (root_mem_withRootVal_iff K S hS p).symm⟩

/-- Every `X`-variant `K₂` of `K₁` is Kripke-isomorphic to a root-valuation update
`K₁.withRootVal S hS` agreeing with `K₁.root` on `X`. -/
theorem IsVariantOn.exists_withRootVal_iso {X : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.IsVariantOn X K₂) :
    ∃ (S : Set P) (hS : ∀ p ∈ S, ∀ w : K₁.World, w ≠ K₁.root → w ∈ K₁.val p),
      (∀ p ∈ X, p ∈ S ↔ K₁.root ∈ K₁.val p) ∧ (K₁.withRootVal S hS).KripkeIso K₂ := by
  rcases h with ⟨e, hne, hroot⟩
  let S : Set P := {p : P | K₂.root ∈ K₂.val p}
  have hS : ∀ p ∈ S, ∀ w : K₁.World, w ≠ K₁.root → w ∈ K₁.val p := fun p hp w hw ↦
    (hne w hw p).mpr ((K₂.val p).upper (K₂.root_le (e w)) hp)
  refine ⟨S, hS, fun p hp ↦ (hroot p hp).symm, kripkeIso_iff.mpr ⟨e, fun w p ↦ ?_⟩⟩
  by_cases hw : (w : K₁.World) = K₁.root
  · subst hw
    have h1 : (K₁.withRootVal S hS).root ∈ (K₁.withRootVal S hS).val p ↔ p ∈ S :=
      root_mem_withRootVal_iff K₁ S hS p
    have h2 : e K₁.root = K₂.root := orderIso_map_root e
    change (K₁.withRootVal S hS).root ∈ (K₁.withRootVal S hS).val p ↔ e K₁.root ∈ K₂.val p
    rw [h1, h2]; rfl
  · exact (mem_withRootVal_iff_of_ne K₁ S hS hw p).trans (hne w hw p)

/-- `X`-variants weakly validate the exact same intuitionistic formulas. -/
theorem IsVariantOn.weaklyValid_iff {X : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.IsVariantOn X K₂) (φ : IntFormula P) :
    K₁.WeaklyValid φ ↔ K₂.WeaklyValid φ := by
  rcases h.exists_withRootVal_iso with ⟨S, hS, _, hiso⟩
  rw [← weaklyValid_withRootVal_iff K₁ S hS φ]
  exact hiso.weaklyValid_iff φ

end EquivalenceAndVariants
end RootedKripkePoset
end IntFormula

/-! ### Finite Rooted Kripke Completeness -/

namespace IntProvable
section RootedCompleteness
open IntFormula
variable {P : Type u}

/-- Soundness of intuitionistic provability from `∅` in every finite rooted Kripke poset. -/
theorem valid_of_empty {φ : IntFormula P} (h : IntProvable (∅ : Set (IntFormula P)) φ)
    (K : RootedKripkePoset.{u, v} P) : K.Valid φ :=
  h.kripkeValidOn K.val

/-- Finite rooted Kripke completeness: `∅ ⊢_IPC φ` holds iff `φ` is valid in every finite rooted
Kripke poset `K : RootedKripkePoset.{u, 0} P`. -/
theorem empty_iff_forall_rootedKripkePoset_valid {φ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) φ ↔ ∀ K : RootedKripkePoset.{u, 0} P, K.Valid φ := by
  refine ⟨fun h K ↦ valid_of_empty h K, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨W, instP, instF, V, w, hnw⟩ := exists_finite_kripke_countermodel_of_not_intProvable hnot
  let K : RootedKripkePoset.{u, 0} P :=
    { World := Set.Ici w
      root := ⟨w, le_rfl⟩
      root_le' := fun u ↦ u.2
      val := fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.mono_coe _⟩ (V p) }
  exact hnw ((IntFormula.forces_subtype_Ici_iff V w ⟨w, le_rfl⟩ φ).mp (hall K ⟨w, le_rfl⟩))

/-- Finite rooted Kripke completeness for implication: `∅ ⊢_IPC φ → ψ` holds iff every finite
rooted Kripke poset validating `φ` also validates `ψ`. -/
theorem imp_iff_forall_rootedKripkePoset_valid {φ ψ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ↔
      ∀ K : RootedKripkePoset.{u, 0} P, K.Valid φ → K.Valid ψ := by
  rw [empty_iff_forall_rootedKripkePoset_valid]
  refine ⟨fun h K hφ ↦ (K.valid_iff_forces_root ψ).mpr (h K K.root le_rfl (hφ K.root)),
    fun h K ↦ (K.valid_iff_forces_root (φ.imp ψ)).mpr fun w _ hwφ ↦ ?_⟩
  exact (K.valid_generated_iff w ψ).mp (h (K.generated w) ((K.valid_generated_iff w φ).mpr hwφ))

/-- Finite rooted Kripke completeness for bi-implication: `∅ ⊢_IPC φ ↔ ψ` holds iff `φ` and `ψ`
have the exact same finite rooted Kripke models. -/
theorem biimp_iff_forall_rootedKripkePoset_valid {φ ψ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) (φ.biimp ψ) ↔
      ∀ K : RootedKripkePoset.{u, 0} P, K.Valid φ ↔ K.Valid ψ := by
  refine ⟨fun h K ↦ ⟨imp_iff_forall_rootedKripkePoset_valid.mp h.and_elim_left K,
    imp_iff_forall_rootedKripkePoset_valid.mp h.and_elim_right K⟩, fun h ↦ ?_⟩
  exact and_intro (imp_iff_forall_rootedKripkePoset_valid.mpr fun K ↦ (h K).mp)
    (imp_iff_forall_rootedKripkePoset_valid.mpr fun K ↦ (h K).mpr)

end RootedCompleteness
end IntProvable

/-! ### Ghilardi Bounded Bisimulation and Bounded Sub-Bisimulation -/

namespace IntFormula
namespace RootedKripkePoset

section BoundedBisimulation
variable {P : Type u}

/-- Ghilardi's depth-`n` bounded bisimulation $K \rightleftharpoons_n K'$ between finite rooted
Kripke posets. -/
def BoundedBisim : ℕ → RootedKripkePoset.{u, v} P → RootedKripkePoset.{u, w} P → Prop
  | 0, K, K' => ∀ p : P, K.root ∈ K.val p ↔ K'.root ∈ K'.val p
  | n + 1, K, K' =>
      (∀ w : K.World, ∃ w' : K'.World, (K.generated w).BoundedBisim n (K'.generated w')) ∧
      (∀ w' : K'.World, ∃ w : K.World, (K.generated w).BoundedBisim n (K'.generated w'))

/-- Definitional unfolding of `RootedKripkePoset.BoundedBisim`. -/
lemma boundedBisim_def (n : ℕ) (K : RootedKripkePoset.{u, v} P)
    (K' : RootedKripkePoset.{u, w} P) :
    K.BoundedBisim n K' =
      match n with
      | 0 => ∀ p : P, K.root ∈ K.val p ↔ K'.root ∈ K'.val p
      | m + 1 =>
          (∀ w : K.World, ∃ w' : K'.World, (K.generated w).BoundedBisim m (K'.generated w')) ∧
          (∀ w' : K'.World, ∃ w : K.World, (K.generated w).BoundedBisim m (K'.generated w')) := by
  cases n <;> rfl

/-- Base clause of `RootedKripkePoset.BoundedBisim` at depth `0`. -/
@[simp, grind =] lemma boundedBisim_zero (K : RootedKripkePoset.{u, v} P)
    (K' : RootedKripkePoset.{u, w} P) :
    K.BoundedBisim 0 K' ↔ ∀ p : P, K.root ∈ K.val p ↔ K'.root ∈ K'.val p := Iff.rfl

/-- Successor clause of `RootedKripkePoset.BoundedBisim` at depth `n + 1`. -/
@[simp, grind =] lemma boundedBisim_succ (n : ℕ) (K : RootedKripkePoset.{u, v} P)
    (K' : RootedKripkePoset.{u, w} P) :
    K.BoundedBisim (n + 1) K' ↔
      (∀ w : K.World, ∃ w' : K'.World, (K.generated w).BoundedBisim n (K'.generated w')) ∧
      (∀ w' : K'.World, ∃ w : K.World, (K.generated w).BoundedBisim n (K'.generated w')) := Iff.rfl

/-- Ghilardi's depth-`n` bounded sub-bisimulation $K \le_n K'$ between finite rooted Kripke
posets. -/
def BoundedSubBisim : ℕ → RootedKripkePoset.{u, v} P → RootedKripkePoset.{u, w} P → Prop
  | 0, K, K' => ∀ p : P, K'.root ∈ K'.val p → K.root ∈ K.val p
  | n + 1, K, K' =>
      ∀ w : K.World, ∃ w' : K'.World, (K.generated w).BoundedBisim n (K'.generated w')

/-- Definitional unfolding of `RootedKripkePoset.BoundedSubBisim`. -/
lemma boundedSubBisim_def (n : ℕ) (K : RootedKripkePoset.{u, v} P)
    (K' : RootedKripkePoset.{u, w} P) :
    K.BoundedSubBisim n K' =
      match n with
      | 0 => ∀ p : P, K'.root ∈ K'.val p → K.root ∈ K.val p
      | m + 1 =>
          ∀ w : K.World, ∃ w' : K'.World, (K.generated w).BoundedBisim m (K'.generated w') := by
  cases n <;> rfl

/-- Base clause of `RootedKripkePoset.BoundedSubBisim` at depth `0`. -/
@[simp, grind =] lemma boundedSubBisim_zero (K : RootedKripkePoset.{u, v} P)
    (K' : RootedKripkePoset.{u, w} P) :
    K.BoundedSubBisim 0 K' ↔ ∀ p : P, K'.root ∈ K'.val p → K.root ∈ K.val p := Iff.rfl

/-- Successor clause of `RootedKripkePoset.BoundedSubBisim` at depth `n + 1`. -/
@[simp, grind =] lemma boundedSubBisim_succ (n : ℕ) (K : RootedKripkePoset.{u, v} P)
    (K' : RootedKripkePoset.{u, w} P) :
    K.BoundedSubBisim (n + 1) K' ↔
      ∀ w : K.World, ∃ w' : K'.World, (K.generated w).BoundedBisim n (K'.generated w') := Iff.rfl

/-- Reflexivity of `RootedKripkePoset.BoundedBisim`. -/
theorem BoundedBisim.refl (n : ℕ) (K : RootedKripkePoset.{u, v} P) : K.BoundedBisim n K := by
  induction n generalizing K with
  | zero => intro p; rfl
  | succ n ih => exact ⟨fun w ↦ ⟨w, ih (K.generated w)⟩, fun w ↦ ⟨w, ih (K.generated w)⟩⟩

/-- Symmetry of `RootedKripkePoset.BoundedBisim`. -/
theorem BoundedBisim.symm {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedBisim n K') : K'.BoundedBisim n K := by
  induction n generalizing K K' with
  | zero => intro p; exact (h p).symm
  | succ n ih =>
    refine ⟨fun w' ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨w, hw⟩ := h.2 w'; exact ⟨w, ih hw⟩
    · obtain ⟨w', hw'⟩ := h.1 w; exact ⟨w', ih hw'⟩

/-- Transitivity of `RootedKripkePoset.BoundedBisim`. -/
theorem BoundedBisim.trans {n : ℕ} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} {K₃ : RootedKripkePoset.{u, z} P}
    (h₁₂ : K₁.BoundedBisim n K₂) (h₂₃ : K₂.BoundedBisim n K₃) : K₁.BoundedBisim n K₃ := by
  induction n generalizing K₁ K₂ K₃ with
  | zero => intro p; exact (h₁₂ p).trans (h₂₃ p)
  | succ n ih =>
    refine ⟨fun w₁ ↦ ?_, fun w₃ ↦ ?_⟩
    · obtain ⟨w₂, h₁⟩ := h₁₂.1 w₁; obtain ⟨w₃, h₂⟩ := h₂₃.1 w₂; exact ⟨w₃, ih h₁ h₂⟩
    · obtain ⟨w₂, h₂⟩ := h₂₃.2 w₃; obtain ⟨w₁, h₁⟩ := h₁₂.2 w₂; exact ⟨w₁, ih h₁ h₂⟩

/-- Every depth-`n` bounded bisimulation is a depth-`n` bounded sub-bisimulation. -/
theorem BoundedBisim.toSubBisim {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedBisim n K') : K.BoundedSubBisim n K' := by
  cases n with
  | zero => exact fun p hp ↦ (h p).mpr hp
  | succ _ => exact h.1

/-- Depth-`n` bounded bisimulation is the symmetrization of depth-`n` bounded sub-bisimulation. -/
theorem boundedBisim_iff_subBisim_and_subBisim {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} :
    K.BoundedBisim n K' ↔ K.BoundedSubBisim n K' ∧ K'.BoundedSubBisim n K := by
  refine ⟨fun h ↦ ⟨h.toSubBisim, h.symm.toSubBisim⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  cases n with
  | zero => exact fun p ↦ ⟨h₂ p, h₁ p⟩
  | succ _ =>
    refine ⟨h₁, fun w' ↦ ?_⟩
    obtain ⟨w, hw⟩ := h₂ w'; exact ⟨w, hw.symm⟩

/-- Decreasing depth along `BoundedBisim`: `K ⇌_{n+1} K'` implies `K ⇌_n K'`. -/
theorem BoundedBisim.of_succ {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedBisim (n + 1) K') : K.BoundedBisim n K' := by
  induction n generalizing K K' with
  | zero =>
    intro p
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨w, hw⟩ := h.2 K'.root; exact (hw p).mp ((K.val p).upper (K.root_le w) hp)
    · obtain ⟨w', hw'⟩ := h.1 K.root; exact (hw' p).mpr ((K'.val p).upper (K'.root_le w') hp)
  | succ n ih =>
    refine ⟨fun w ↦ ?_, fun w' ↦ ?_⟩
    · obtain ⟨w', hw'⟩ := h.1 w; exact ⟨w', ih hw'⟩
    · obtain ⟨w, hw⟩ := h.2 w'; exact ⟨w, ih hw⟩

/-- Monotonicity of `BoundedBisim` under depth decrease `m ≤ n`. -/
theorem BoundedBisim.of_le {m n : ℕ} (hmn : m ≤ n) {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedBisim n K') : K.BoundedBisim m K' := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- Reflexivity of `RootedKripkePoset.BoundedSubBisim`. -/
theorem BoundedSubBisim.refl (n : ℕ) (K : RootedKripkePoset.{u, v} P) :
    K.BoundedSubBisim n K := (BoundedBisim.refl n K).toSubBisim

/-- Transitivity of `RootedKripkePoset.BoundedSubBisim`. -/
theorem BoundedSubBisim.trans {n : ℕ} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} {K₃ : RootedKripkePoset.{u, z} P}
    (h₁₂ : K₁.BoundedSubBisim n K₂) (h₂₃ : K₂.BoundedSubBisim n K₃) :
    K₁.BoundedSubBisim n K₃ := by
  cases n with
  | zero => exact fun p hp ↦ h₁₂ p (h₂₃ p hp)
  | succ _ =>
    intro w₁
    obtain ⟨w₂, h₁⟩ := h₁₂ w₁; obtain ⟨w₃, h₂⟩ := h₂₃ w₂; exact ⟨w₃, h₁.trans h₂⟩

/-- Decreasing depth along `BoundedSubBisim`: `K ≤_{n+1} K'` implies `K ≤_n K'`. -/
theorem BoundedSubBisim.of_succ {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedSubBisim (n + 1) K') :
    K.BoundedSubBisim n K' := by
  cases n with
  | zero =>
    intro p hp; obtain ⟨w', hw'⟩ := h K.root
    exact (hw' p).mpr ((K'.val p).upper (K'.root_le w') hp)
  | succ _ => intro w; obtain ⟨w', hw'⟩ := h w; exact ⟨w', hw'.of_succ⟩

/-- Monotonicity of `BoundedSubBisim` under depth decrease `m ≤ n`. -/
theorem BoundedSubBisim.of_le {m n : ℕ} (hmn : m ≤ n) {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedSubBisim n K') : K.BoundedSubBisim m K' := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

private lemma kripkeIso_generated_of_orderIso {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (e : K₁.World ≃o K₂.World)
    (he : ∀ (w : K₁.World) (p : P), w ∈ K₁.val p ↔ e w ∈ K₂.val p) (w : K₁.World) :
    (K₁.generated w).KripkeIso (K₂.generated (e w)) := by
  rw [kripkeIso_iff]
  let e' : Set.Ici w ≃o Set.Ici (e w) :=
    { toFun := fun u ↦ ⟨e u.1, e.monotone u.2⟩
      invFun := fun u' ↦ ⟨e.symm u'.1, by
        have h : e.symm (e w) ≤ e.symm u'.1 := e.symm.monotone u'.2
        rwa [e.symm_apply_apply] at h⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun u' ↦ Subtype.ext (e.apply_symm_apply u'.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  exact ⟨e', fun u p ↦ he u.1 p⟩

/-- Kripke-isomorphic rooted Kripke posets are depth-`n` bisimilar for every `n : ℕ`. -/
theorem BoundedBisim.of_kripkeIso (n : ℕ) {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.KripkeIso K₂) : K₁.BoundedBisim n K₂ := by
  induction n generalizing K₁ K₂ with
  | zero =>
    rcases kripkeIso_iff.mp h with ⟨e, he⟩
    intro p; rw [← orderIso_map_root e]; exact he K₁.root p
  | succ n ih =>
    rcases kripkeIso_iff.mp h with ⟨e, he⟩
    refine ⟨fun w₁ ↦ ⟨e w₁, ih (kripkeIso_generated_of_orderIso e he w₁)⟩, fun w₂ ↦ ?_⟩
    refine ⟨e.symm w₂, ?_⟩
    simpa only [e.apply_symm_apply] using ih (kripkeIso_generated_of_orderIso e he (e.symm w₂))

/-- Iterated generated submodels are depth-`n` bisimilar to the directly generated submodel. -/
theorem BoundedBisim.generated_generated (n : ℕ) (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (u : (K.generated w).World) : ((K.generated w).generated u).BoundedBisim n (K.generated u.1) :=
  BoundedBisim.of_kripkeIso n (generated_generated_kripkeIso K w u)

/-- Every generated submodel `K.generated w` is depth-`n` sub-bisimilar to `K`. -/
theorem boundedSubBisim_generated_self (n : ℕ) (K : RootedKripkePoset.{u, v} P) (w : K.World) :
    (K.generated w).BoundedSubBisim n K := by
  cases n with
  | zero => exact fun p hp ↦ (K.val p).upper (K.root_le w) hp
  | succ n => exact fun u ↦ ⟨u.1, BoundedBisim.generated_generated n K w u⟩

end BoundedBisimulation

/-! ### Finite Signature Invariants and Finite Representative Extraction -/

section Signatures
variable {P : Type u}

/-- Iterated powerset type hosting depth-`n` bisimulation signatures over `P`. -/
abbrev SigType (P : Type u) : ℕ → Type u
  | 0 => Set P
  | n + 1 => Set (SigType P n)

/-- When `P` is finite, `SigType P n` is finite for every `n : ℕ`. -/
instance instFiniteSigType [Finite P] : (n : ℕ) → Finite (SigType P n)
  | 0 => inferInstanceAs (Finite (Set P))
  | n + 1 =>
    have := instFiniteSigType n
    inferInstanceAs (Finite (Set (SigType P n)))

/-- Depth-`n` bisimulation signature of a finite rooted Kripke poset `K`. -/
def sig : (n : ℕ) → RootedKripkePoset.{u, v} P → SigType P n
  | 0, K => {p : P | K.root ∈ K.val p}
  | n + 1, K => Set.range fun w : K.World ↦ (K.generated w).sig n

/-- Depth-`0` signature of `K` is the set of atoms forced at `K.root`. -/
@[simp, grind =] lemma sig_zero (K : RootedKripkePoset.{u, v} P) :
    K.sig 0 = {p : P | K.root ∈ K.val p} := rfl

/-- Depth-`n + 1` signature of `K` is the set of depth-`n` signatures of generated submodels. -/
@[simp, grind =] lemma sig_succ (n : ℕ) (K : RootedKripkePoset.{u, v} P) :
    K.sig (n + 1) = Set.range fun w : K.World ↦ (K.generated w).sig n := rfl

/-- Two rooted Kripke posets are depth-`n` bisimilar iff they have identical depth-`n`
signatures. -/
theorem boundedBisim_iff_sig_eq {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} : K.BoundedBisim n K' ↔ K.sig n = K'.sig n := by
  induction n generalizing K K' with
  | zero => rw [boundedBisim_zero, sig_zero, sig_zero, Set.ext_iff]; rfl
  | succ n ih =>
    rw [boundedBisim_succ, sig_succ, sig_succ, Set.ext_iff]
    refine ⟨fun ⟨h₁, h₂⟩ s ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun w ↦ ?_, fun w' ↦ ?_⟩⟩
    · rintro ⟨w, rfl⟩; obtain ⟨w', hw'⟩ := h₁ w; exact ⟨w', (ih.mp hw').symm⟩
    · rintro ⟨w', rfl⟩; obtain ⟨w, hw⟩ := h₂ w'; exact ⟨w, ih.mp hw⟩
    · obtain ⟨w', hw'⟩ := (h ((K.generated w).sig n)).mp ⟨w, rfl⟩; exact ⟨w', ih.mpr hw'.symm⟩
    · obtain ⟨w, hw⟩ := (h ((K'.generated w').sig n)).mpr ⟨w', rfl⟩; exact ⟨w, ih.mpr hw⟩

/-- Depth-`0` bounded sub-bisimulation `K ≤_0 K'` holds iff `K'.sig 0 ⊆ K.sig 0`. -/
theorem boundedSubBisim_zero_iff_sig_subset {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} : K.BoundedSubBisim 0 K' ↔ K'.sig 0 ⊆ K.sig 0 := Iff.rfl

/-- Depth-`n + 1` bounded sub-bisimulation `K ≤_{n + 1} K'` holds iff
`K.sig (n + 1) ⊆ K'.sig (n + 1)`. -/
theorem boundedSubBisim_succ_iff_sig_subset {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} :
    K.BoundedSubBisim (n + 1) K' ↔ K.sig (n + 1) ⊆ K'.sig (n + 1) := by
  rw [boundedSubBisim_succ, sig_succ, sig_succ, Set.range_subset_iff]
  refine forall_congr' fun _ ↦ ?_
  simp only [Set.mem_range, boundedBisim_iff_sig_eq, eq_comm]

/-- Over a finite variable type `P`, every class `𝒦` of finite rooted Kripke posets admits a
finite set of depth-`n` bisimulation representatives inside `𝒦`. -/
theorem exists_finset_boundedBisim_reps [Finite P] (n : ℕ)
    (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    ∃ F : Finset (RootedKripkePoset.{u, v} P),
      (↑F : Set (RootedKripkePoset.{u, v} P)) ⊆ 𝒦 ∧
      ∀ K ∈ 𝒦, ∃ K' ∈ F, K.BoundedBisim n K' := by
  classical
  let S : Finset (SigType P n) := (Set.toFinite ((sig n) '' 𝒦)).toFinset
  have hS : ∀ s : {s // s ∈ S}, ∃ K ∈ 𝒦, K.sig n = s.1 := fun s ↦
    (Set.Finite.mem_toFinset _).mp s.2
  let F : Finset (RootedKripkePoset.{u, v} P) := S.attach.image fun s ↦ Classical.choose (hS s)
  refine ⟨F, fun K hK ↦ ?_, fun K hK ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hK) with ⟨s, _, rfl⟩
    exact (Classical.choose_spec (hS s)).1
  · have hmem : K.sig n ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨K, hK, rfl⟩
    let s : {s // s ∈ S} := ⟨K.sig n, hmem⟩
    refine ⟨Classical.choose (hS s), Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩, ?_⟩
    exact boundedBisim_iff_sig_eq.mpr (Classical.choose_spec (hS s)).2.symm

end Signatures

/-! ### Depth-Bounded Formula Preservation -/

section Preservation
variable {P : Type u}

private theorem valid_of_boundedSubBisim_aux {φ : IntFormula P} :
    ∀ {n : ℕ} {K : RootedKripkePoset.{u, v} P} {K' : RootedKripkePoset.{u, w} P},
      φ.impDepth ≤ n →
      (K.BoundedSubBisim n K' → K'.Valid φ → K.Valid φ) ∧
      (K'.BoundedSubBisim n K → K.Valid φ → K'.Valid φ) := by
  induction φ with
  | var p =>
    intro n K K' _
    refine ⟨fun h hv ↦ (K.valid_iff_forces_root (.var p)).mpr ?_,
      fun h hv ↦ (K'.valid_iff_forces_root (.var p)).mpr ?_⟩
    · exact (h.of_le (Nat.zero_le n)) p ((K'.valid_iff_forces_root (.var p)).mp hv)
    · exact (h.of_le (Nat.zero_le n)) p ((K.valid_iff_forces_root (.var p)).mp hv)
  | bot =>
    intro n K K' _
    exact ⟨fun _ hv ↦ ((K'.valid_iff_forces_root .bot).mp hv).elim,
      fun _ hv ↦ ((K.valid_iff_forces_root .bot).mp hv).elim⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro n K K' hd
    have hd₁ : φ₁.impDepth ≤ n := (le_max_left _ _).trans hd
    have hd₂ : φ₂.impDepth ≤ n := (le_max_right _ _).trans hd
    refine ⟨fun h hv ↦ ?_, fun h hv ↦ ?_⟩
    · rw [valid_iff_forces_root, forces_and, ← valid_iff_forces_root,
        ← valid_iff_forces_root] at hv ⊢
      exact ⟨(ih₁ hd₁).1 h hv.1, (ih₂ hd₂).1 h hv.2⟩
    · rw [valid_iff_forces_root, forces_and, ← valid_iff_forces_root,
        ← valid_iff_forces_root] at hv ⊢
      exact ⟨(ih₁ hd₁).2 h hv.1, (ih₂ hd₂).2 h hv.2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro n K K' hd
    have hd₁ : φ₁.impDepth ≤ n := (le_max_left _ _).trans hd
    have hd₂ : φ₂.impDepth ≤ n := (le_max_right _ _).trans hd
    refine ⟨fun h hv ↦ ?_, fun h hv ↦ ?_⟩
    · rw [valid_iff_forces_root, forces_or, ← valid_iff_forces_root,
        ← valid_iff_forces_root] at hv ⊢
      exact hv.imp ((ih₁ hd₁).1 h) ((ih₂ hd₂).1 h)
    · rw [valid_iff_forces_root, forces_or, ← valid_iff_forces_root,
        ← valid_iff_forces_root] at hv ⊢
      exact hv.imp ((ih₁ hd₁).2 h) ((ih₂ hd₂).2 h)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro n K K' hd
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ hd).elim
    | succ m =>
      have hd' : max φ₁.impDepth φ₂.impDepth ≤ m := Nat.le_of_succ_le_succ hd
      have hd₁ : φ₁.impDepth ≤ m := (le_max_left _ _).trans hd'
      have hd₂ : φ₂.impDepth ≤ m := (le_max_right _ _).trans hd'
      refine ⟨fun h hv ↦ (K.valid_iff_forces_root (φ₁.imp φ₂)).mpr fun u _ hu₁ ↦ ?_,
        fun h hv ↦ (K'.valid_iff_forces_root (φ₁.imp φ₂)).mpr fun u' _ hu₁' ↦ ?_⟩
      · obtain ⟨u', hb⟩ := h u
        have h1 : (K'.generated u').Valid φ₁ :=
          (ih₁ hd₁).2 hb.symm.toSubBisim ((K.valid_generated_iff u φ₁).mpr hu₁)
        have h2 : (K'.generated u').Valid φ₂ :=
          (K'.valid_generated_iff u' φ₂).mpr (hv u' le_rfl ((K'.valid_generated_iff u' φ₁).mp h1))
        exact (K.valid_generated_iff u φ₂).mp ((ih₂ hd₂).1 hb.toSubBisim h2)
      · obtain ⟨u, hb⟩ := h u'
        have h1 : (K.generated u).Valid φ₁ :=
          (ih₁ hd₁).1 hb.symm.toSubBisim ((K'.valid_generated_iff u' φ₁).mpr hu₁')
        have h2 : (K.generated u).Valid φ₂ :=
          (K.valid_generated_iff u φ₂).mpr (hv u le_rfl ((K.valid_generated_iff u φ₁).mp h1))
        exact (K'.valid_generated_iff u' φ₂).mp ((ih₂ hd₂).2 hb.toSubBisim h2)

/-- Depth-bounded preservation along bounded sub-bisimulation: if $K \le_n K'$ and `φ.impDepth ≤ n`,
then validity of `φ` in `K'` implies validity of `φ` in `K`. -/
theorem BoundedSubBisim.valid_of_impDepth_le {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedSubBisim n K') {φ : IntFormula P}
    (hd : φ.impDepth ≤ n) (hvalid : K'.Valid φ) : K.Valid φ :=
  (valid_of_boundedSubBisim_aux hd).1 h hvalid

/-- Depth-bounded invariance under bounded bisimulation: if $K \rightleftharpoons_n K'$ and
`φ.impDepth ≤ n`, then `K` and `K'` agree on the validity of `φ`. -/
theorem BoundedBisim.valid_iff_of_impDepth_le {n : ℕ} {K : RootedKripkePoset.{u, v} P}
    {K' : RootedKripkePoset.{u, w} P} (h : K.BoundedBisim n K') {φ : IntFormula P}
    (hd : φ.impDepth ≤ n) : K.Valid φ ↔ K'.Valid φ :=
  ⟨fun hv ↦ h.symm.toSubBisim.valid_of_impDepth_le hd hv,
    fun hv ↦ h.toSubBisim.valid_of_impDepth_le hd hv⟩

end Preservation

/-! ### Stability, Downward Closure, and Characterization of `Mod(A)` -/

section DownwardClosureAndCharacterization
variable {P : Type u}

/-- A class `𝒦` of finite rooted Kripke posets is *stable* if it is closed under generated
submodels. -/
def IsStable (𝒦 : Set (RootedKripkePoset.{u, v} P)) : Prop :=
  ∀ K ∈ 𝒦, ∀ w : K.World, K.generated w ∈ 𝒦

/-- Definitional unfolding of `RootedKripkePoset.IsStable`. -/
lemma isStable_def (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    IsStable 𝒦 = ∀ K ∈ 𝒦, ∀ w : K.World, K.generated w ∈ 𝒦 := rfl

/-- Characterization of `RootedKripkePoset.IsStable`. -/
@[grind =] theorem isStable_iff {𝒦 : Set (RootedKripkePoset.{u, v} P)} :
    IsStable 𝒦 ↔ ∀ K ∈ 𝒦, ∀ w : K.World, K.generated w ∈ 𝒦 := Iff.rfl

/-- A class `𝒦` of finite rooted Kripke posets is `≤_n`-downward closed if `K' ≤_n K ∈ 𝒦`
implies `K' ∈ 𝒦`. -/
def IsDownwardClosed (n : ℕ) (𝒦 : Set (RootedKripkePoset.{u, v} P)) : Prop :=
  ∀ K' : RootedKripkePoset.{u, v} P, ∀ K ∈ 𝒦, K'.BoundedSubBisim n K → K' ∈ 𝒦

/-- Definitional unfolding of `RootedKripkePoset.IsDownwardClosed`. -/
lemma isDownwardClosed_def (n : ℕ) (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    IsDownwardClosed n 𝒦 =
      ∀ K' : RootedKripkePoset.{u, v} P, ∀ K ∈ 𝒦, K'.BoundedSubBisim n K → K' ∈ 𝒦 := rfl

/-- Characterization of `RootedKripkePoset.IsDownwardClosed`. -/
@[grind =] theorem isDownwardClosed_iff {n : ℕ} {𝒦 : Set (RootedKripkePoset.{u, v} P)} :
    IsDownwardClosed n 𝒦 ↔
      ∀ K' : RootedKripkePoset.{u, v} P, ∀ K ∈ 𝒦, K'.BoundedSubBisim n K → K' ∈ 𝒦 := Iff.rfl

/-- Depth-`n` downward closure $\langle \mathcal{K} \rangle_n$ of a class `𝒦` of finite rooted
Kripke posets. -/
def downwardClosure (n : ℕ) (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    Set (RootedKripkePoset.{u, v} P) :=
  {K | ∃ K' ∈ 𝒦, K.BoundedSubBisim n K'}

/-- Definitional unfolding of `RootedKripkePoset.downwardClosure`. -/
lemma downwardClosure_def (n : ℕ) (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    downwardClosure n 𝒦 = {K | ∃ K' ∈ 𝒦, K.BoundedSubBisim n K'} := rfl

/-- Membership characterization for `RootedKripkePoset.downwardClosure`. -/
@[simp, grind =] theorem mem_downwardClosure_iff {n : ℕ} {𝒦 : Set (RootedKripkePoset.{u, v} P)}
    {K : RootedKripkePoset.{u, v} P} :
    K ∈ downwardClosure n 𝒦 ↔ ∃ K' ∈ 𝒦, K.BoundedSubBisim n K' := Iff.rfl

/-- Every `≤_n`-downward-closed class of finite rooted Kripke posets is stable. -/
theorem IsDownwardClosed.isStable {n : ℕ} {𝒦 : Set (RootedKripkePoset.{u, v} P)}
    (h : IsDownwardClosed n 𝒦) : IsStable 𝒦 :=
  fun K hK w ↦ h (K.generated w) K hK (boundedSubBisim_generated_self n K w)

/-- Every class `𝒦` is contained in its depth-`n` downward closure. -/
theorem subset_downwardClosure (n : ℕ) (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    𝒦 ⊆ downwardClosure n 𝒦 := fun K hK ↦ ⟨K, hK, BoundedSubBisim.refl n K⟩

/-- The depth-`n` downward closure `downwardClosure n 𝒦` is `≤_n`-downward closed. -/
theorem isDownwardClosed_downwardClosure (n : ℕ) (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    IsDownwardClosed n (downwardClosure n 𝒦) := by
  rintro K' K ⟨K₀, hK₀, hKK₀⟩ hK'K; exact ⟨K₀, hK₀, hK'K.trans hKK₀⟩

/-- The depth-`n` downward closure `downwardClosure n 𝒦` is stable. -/
theorem isStable_downwardClosure (n : ℕ) (𝒦 : Set (RootedKripkePoset.{u, v} P)) :
    IsStable (downwardClosure n 𝒦) := (isDownwardClosed_downwardClosure n 𝒦).isStable

/-- A class `𝒦` coincides with its depth-`n` downward closure iff `𝒦` is `≤_n`-downward closed. -/
theorem downwardClosure_eq_self_iff {n : ℕ} {𝒦 : Set (RootedKripkePoset.{u, v} P)} :
    downwardClosure n 𝒦 = 𝒦 ↔ IsDownwardClosed n 𝒦 :=
  ⟨fun h _ K hK hsub ↦ h ▸ ⟨K, hK, hsub⟩,
    fun h ↦ Set.Subset.antisymm (fun K ⟨K', hK', hsub⟩ ↦ h K K' hK' hsub)
      (subset_downwardClosure n 𝒦)⟩

private def listDisj : List (IntFormula P) → IntFormula P
  | [] => .bot
  | φ :: l => φ.or (listDisj l)

private lemma impDepth_listDisj_le {n : ℕ} {l : List (IntFormula P)}
    (hl : ∀ φ ∈ l, φ.impDepth ≤ n) : (listDisj l).impDepth ≤ n := by
  induction l with
  | nil => exact Nat.zero_le n
  | cons φ l ih =>
    simp only [listDisj, IntFormula.impDepth_or]
    exact max_le (hl φ List.mem_cons_self) (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

private lemma valid_listDisj_iff (K : RootedKripkePoset.{u, v} P) (l : List (IntFormula P)) :
    K.Valid (listDisj l) ↔ ∃ φ ∈ l, K.Valid φ := by
  induction l with
  | nil => simp [listDisj]
  | cons φ l ih =>
    rw [listDisj, valid_iff_forces_root, forces_or, ← valid_iff_forces_root,
      ← valid_iff_forces_root, ih]
    simp

private def listConj : List (IntFormula P) → IntFormula P
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: l => φ.and (listConj (ψ :: l))

private lemma impDepth_listConj_le_of_ne_nil {n : ℕ} {l : List (IntFormula P)} (hne : l ≠ [])
    (hl : ∀ φ ∈ l, φ.impDepth ≤ n) : (listConj l).impDepth ≤ n := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons φ l ih =>
    cases l with
    | nil => exact hl φ List.mem_cons_self
    | cons ψ l' =>
      simp only [listConj, IntFormula.impDepth_and]
      exact max_le (hl φ List.mem_cons_self)
        (ih (List.cons_ne_nil ψ l') fun θ hθ ↦ hl θ (List.mem_cons_of_mem φ hθ))

private lemma impDepth_listConj_le {n : ℕ} (hn : 1 ≤ n) {l : List (IntFormula P)}
    (hl : ∀ φ ∈ l, φ.impDepth ≤ n) : (listConj l).impDepth ≤ n := by
  cases l with
  | nil => exact hn
  | cons φ l => exact impDepth_listConj_le_of_ne_nil (List.cons_ne_nil φ l) hl

private lemma valid_listConj_iff (K : RootedKripkePoset.{u, v} P) (l : List (IntFormula P)) :
    K.Valid (listConj l) ↔ ∀ φ ∈ l, K.Valid φ := by
  induction l with
  | nil => simp [listConj]
  | cons φ l ih =>
    cases l with
    | nil => simp [listConj]
    | cons ψ l' =>
      rw [listConj, valid_iff_forces_root, forces_and, ← valid_iff_forces_root,
        ← valid_iff_forces_root, ih]
      simp

private noncomputable def finList {α : Type*} [Finite α] (S : Set α) : List α :=
  by classical exact (Set.toFinite S).toFinset.toList

private lemma mem_finList_iff {α : Type*} [Finite α] (S : Set α) (x : α) :
    x ∈ finList S ↔ x ∈ S := by
  classical simp [finList]

private noncomputable def atomConj [Finite P] (s : Set P) : IntFormula P :=
  listConj ((finList s).map IntFormula.var)

private lemma valid_atomConj_iff [Finite P] (K : RootedKripkePoset.{u, v} P) (s : Set P) :
    K.Valid (atomConj s) ↔ s ⊆ K.sig 0 := by
  rw [atomConj, valid_listConj_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mem_finList_iff, valid_iff_forces_root, forces_var, sig_zero]
  rfl

private lemma impDepth_atomConj_eq_zero [Finite P] {s : Set P} (hs : s.Nonempty) :
    (atomConj s).impDepth ≤ 0 := by
  rcases hs with ⟨p, hp⟩
  have hne : (finList s).map IntFormula.var ≠ [] := by
    intro h
    have hmem : IntFormula.var p ∈ (finList s).map IntFormula.var :=
      List.mem_map.mpr ⟨p, (mem_finList_iff s p).mpr hp, rfl⟩
    rw [h] at hmem; exact List.not_mem_nil hmem
  refine impDepth_listConj_le_of_ne_nil hne fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨q, _, rfl⟩; exact le_rfl

private noncomputable def atomDisjCompl [Finite P] (s : Set P) : IntFormula P :=
  listDisj ((finList sᶜ).map IntFormula.var)

private lemma valid_atomDisjCompl_iff [Finite P] (K : RootedKripkePoset.{u, v} P) (s : Set P) :
    K.Valid (atomDisjCompl s) ↔ ¬ K.sig 0 ⊆ s := by
  rw [atomDisjCompl, valid_listDisj_iff]
  simp only [List.mem_map, exists_exists_and_eq_and, mem_finList_iff, Set.mem_compl_iff,
    valid_iff_forces_root, forces_var, sig_zero, Set.subset_def, Set.mem_ofPred_eq, not_forall]
  exact ⟨fun ⟨p, hp, hK⟩ ↦ ⟨p, hK, hp⟩, fun ⟨p, hK, hp⟩ ↦ ⟨p, hp, hK⟩⟩

private lemma impDepth_atomDisjCompl_eq_zero [Finite P] (s : Set P) :
    (atomDisjCompl s).impDepth ≤ 0 := by
  refine impDepth_listDisj_le fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨_, _, rfl⟩; exact le_rfl

private noncomputable def excludeSig [Finite P] : (n : ℕ) → SigType P n → IntFormula P
  | 0, s =>
    by classical exact if s = ∅ then atomDisjCompl ∅ else (atomConj s).imp (atomDisjCompl s)
  | n + 1, t =>
    (listConj ((finList tᶜ).map (excludeSig n))).imp (listDisj ((finList t).map (excludeSig n)))

private lemma impDepth_excludeSig_le [Finite P] :
    ∀ (n : ℕ) (s : SigType P n), (excludeSig n s).impDepth ≤ n + 1
  | 0, s => by
    classical
    dsimp [excludeSig]
    split_ifs with hs
    · exact (impDepth_atomDisjCompl_eq_zero ∅).trans (Nat.zero_le 1)
    · rw [IntFormula.impDepth_imp]
      exact Nat.succ_le_succ (max_le
        (impDepth_atomConj_eq_zero (Set.nonempty_iff_ne_empty.mpr hs))
        (impDepth_atomDisjCompl_eq_zero s))
  | n + 1, t => by
    change max (listConj ((finList tᶜ).map (excludeSig n))).impDepth
        (listDisj ((finList t).map (excludeSig n))).impDepth + 1 ≤ n + 1 + 1
    refine Nat.succ_le_succ (max_le (impDepth_listConj_le (Nat.succ_pos n) ?_)
      (impDepth_listDisj_le ?_))
    · intro φ hφ; rcases List.mem_map.mp hφ with ⟨u, _, rfl⟩; exact impDepth_excludeSig_le n u
    · intro φ hφ; rcases List.mem_map.mp hφ with ⟨u, _, rfl⟩; exact impDepth_excludeSig_le n u

private lemma valid_excludeSig_iff [Finite P] :
    ∀ (n : ℕ) (s : SigType P n) (K : RootedKripkePoset.{u, v} P),
      K.Valid (excludeSig n s) ↔ s ∉ K.sig (n + 1)
  | 0, s, K => by
    classical
    dsimp [excludeSig]
    split_ifs with hs
    · subst hs
      rw [valid_atomDisjCompl_iff, Set.subset_empty_iff]
      refine ⟨fun hne hmem ↦ ?_, fun hnot hempty ↦ hnot ⟨K.root, hempty⟩⟩
      rcases hmem with ⟨w, hw⟩
      have hw' : (K.generated w).sig 0 = ∅ := hw
      refine hne (Set.eq_empty_of_forall_notMem fun p hp ↦ ?_)
      have hwp : p ∈ (K.generated w).sig 0 := (K.val p).upper (K.root_le w) hp
      rw [hw'] at hwp; exact hwp
    · rw [valid_iff_forces_root, forces_imp]
      refine ⟨fun h hmem ↦ ?_, fun hnot w _ hw ↦ ?_⟩
      · rcases hmem with ⟨w, hw⟩
        have hw' : (K.generated w).sig 0 = s := hw
        have h1 : K.Forces w (atomConj s) :=
          (K.valid_generated_iff w _).mp ((valid_atomConj_iff (K.generated w) s).mpr (by rw [hw']))
        have h2 : ¬ (K.generated w).sig 0 ⊆ s :=
          (valid_atomDisjCompl_iff (K.generated w) s).mp
            ((K.valid_generated_iff w _).mpr (h (K.root_le w) h1))
        exact h2 (by rw [hw'])
      · have hsub : s ⊆ (K.generated w).sig 0 :=
          (valid_atomConj_iff (K.generated w) s).mp ((K.valid_generated_iff w _).mpr hw)
        refine (K.valid_generated_iff w _).mp
          ((valid_atomDisjCompl_iff (K.generated w) s).mpr fun hsub' ↦ ?_)
        exact hnot ⟨w, Set.Subset.antisymm hsub' hsub⟩
  | n + 1, t, K => by
    dsimp [excludeSig]
    rw [valid_iff_forces_root, forces_imp]
    have hcone : ∀ M : RootedKripkePoset.{u, v} P,
        M.Valid (listConj ((finList tᶜ).map (excludeSig n))) ↔ M.sig (n + 1) ⊆ t := fun M ↦ by
      rw [valid_listConj_iff]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        mem_finList_iff, Set.mem_compl_iff, valid_excludeSig_iff n]
      exact ⟨fun h u hu ↦ by_contra fun hnot ↦ h u hnot hu, fun h u hu hmem ↦ hu (h hmem)⟩
    have hmiss : ∀ M : RootedKripkePoset.{u, v} P,
        M.Valid (listDisj ((finList t).map (excludeSig n))) ↔ ¬ t ⊆ M.sig (n + 1) := fun M ↦ by
      rw [valid_listDisj_iff]
      simp only [List.mem_map, exists_exists_and_eq_and, mem_finList_iff, valid_excludeSig_iff n,
        Set.subset_def, not_forall]
      exact ⟨fun ⟨a, ha, hna⟩ ↦ ⟨a, ha, hna⟩, fun ⟨a, ha, hna⟩ ↦ ⟨a, ha, hna⟩⟩
    refine ⟨fun h hmem ↦ ?_, fun hnot w _ hw ↦ ?_⟩
    · rcases hmem with ⟨w, hw⟩
      have hw' : (K.generated w).sig (n + 1) = t := hw
      have h1 : K.Forces w (listConj ((finList tᶜ).map (excludeSig n))) :=
        (K.valid_generated_iff w _).mp ((hcone (K.generated w)).mpr (by rw [hw']))
      have h2 : ¬ t ⊆ (K.generated w).sig (n + 1) :=
        (hmiss (K.generated w)).mp ((K.valid_generated_iff w _).mpr (h (K.root_le w) h1))
      exact h2 (by rw [hw'])
    · have hsub : (K.generated w).sig (n + 1) ⊆ t :=
        (hcone (K.generated w)).mp ((K.valid_generated_iff w _).mpr hw)
      refine (K.valid_generated_iff w _).mp ((hmiss (K.generated w)).mpr fun hsub' ↦ ?_)
      exact hnot ⟨w, Set.Subset.antisymm hsub hsub'⟩

/-- **Ghilardi's Characterization of Depth-Bounded Model Classes** (for `1 ≤ n`): over a finite
propositional variable type `P`, a class `𝒦` of finite rooted Kripke posets equals
`{K | K.Valid A}` for some formula `A` with `A.impDepth ≤ n` if and only if `𝒦` is
`≤_n`-downward closed. -/
theorem exists_impDepth_le_and_mod_eq_iff [Finite P] {n : ℕ} (hn : 1 ≤ n)
    {𝒦 : Set (RootedKripkePoset.{u, v} P)} :
    (∃ A : IntFormula P, A.impDepth ≤ n ∧ 𝒦 = {K | K.Valid A}) ↔ IsDownwardClosed n 𝒦 := by
  refine ⟨fun ⟨A, hd, hEq⟩ K' K hK hsub ↦ ?_, fun hdc ↦ ?_⟩
  · subst hEq; exact hsub.valid_of_impDepth_le hd hK
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    let 𝒟 : Set (SigType P (m + 1)) := (sig (m + 1)) '' 𝒦
    let coneForm : SigType P (m + 1) → IntFormula P :=
      fun t ↦ listConj ((finList tᶜ).map (excludeSig m))
    let A : IntFormula P := listDisj ((finList 𝒟).map coneForm)
    have hdepth : A.impDepth ≤ m + 1 := by
      refine impDepth_listDisj_le fun φ hφ ↦ ?_
      rcases List.mem_map.mp hφ with ⟨t, _, rfl⟩
      refine impDepth_listConj_le (Nat.succ_pos m) fun ψ hψ ↦ ?_
      rcases List.mem_map.mp hψ with ⟨u, _, rfl⟩; exact impDepth_excludeSig_le m u
    refine ⟨A, hdepth, Set.ext fun K ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, A, valid_listDisj_iff, List.mem_map, exists_exists_and_eq_and,
      mem_finList_iff]
    have hcone : ∀ t : SigType P (m + 1), K.Valid (coneForm t) ↔ K.sig (m + 1) ⊆ t := fun t ↦ by
      dsimp only [coneForm]
      rw [valid_listConj_iff]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        mem_finList_iff, Set.mem_compl_iff, valid_excludeSig_iff m]
      exact ⟨fun h u hu ↦ by_contra fun hnot ↦ h u hnot hu, fun h u hu hmem ↦ hu (h hmem)⟩
    simp only [hcone, 𝒟, Set.mem_image]
    exact ⟨fun hK ↦ ⟨K.sig (m + 1), ⟨K, hK, rfl⟩, Set.Subset.rfl⟩,
      fun ⟨_, ⟨K', hK', hsig⟩, hsub⟩ ↦
        hdc K K' hK' (boundedSubBisim_succ_iff_sig_subset.mpr (hsig ▸ hsub))⟩

end DownwardClosureAndCharacterization
end RootedKripkePoset

section DepthZeroAndFiniteness
variable {P : Type u}

/-- Every formula of implication depth `0` is refuted in the singleton finite rooted Kripke poset
with empty atomic valuation. -/
theorem exists_not_valid_of_impDepth_eq_zero (φ : IntFormula P)
    (h0 : φ.impDepth = 0) : ∃ K : RootedKripkePoset.{u, 0} P, ¬ K.Valid φ := by
  let K₀ : RootedKripkePoset.{u, 0} P :=
    { World := PUnit, root := PUnit.unit, root_le' := fun _ ↦ le_rfl, val := fun _ ↦ ⊤ }
  refine ⟨K₀, ?_⟩
  rw [RootedKripkePoset.valid_iff_forces_root]
  induction φ with
  | var _ | bot => exact id
  | and _ _ ih₁ _ =>
    rw [IntFormula.impDepth_and, Nat.max_eq_zero_iff] at h0; exact fun h ↦ ih₁ h0.1 h.1
  | or _ _ ih₁ ih₂ =>
    rw [IntFormula.impDepth_or, Nat.max_eq_zero_iff] at h0
    exact fun h ↦ h.elim (ih₁ h0.1) (ih₂ h0.2)
  | imp _ _ _ _ => simp at h0

/-- Sharpness of `1 ≤ n` in `RootedKripkePoset.exists_impDepth_le_and_mod_eq_iff`: `Set.univ` is
`≤_0`-downward closed yet not the model class of any formula of implication depth `≤ 0`. -/
theorem RootedKripkePoset.not_exists_impDepth_zero_and_mod_eq_univ :
    ¬ ∃ A : IntFormula P, A.impDepth ≤ 0 ∧
      (Set.univ : Set (RootedKripkePoset.{u, 0} P)) = {K | K.Valid A} := by
  rintro ⟨A, hA, hEq⟩
  obtain ⟨K, hK⟩ := exists_not_valid_of_impDepth_eq_zero A (Nat.eq_zero_of_le_zero hA)
  exact hK (show K ∈ {K : RootedKripkePoset.{u, 0} P | K.Valid A} from hEq ▸ Set.mem_univ K)

/-- Exact depth-`0` characterization: over a finite variable type `P`, a class `𝒦` of finite
rooted Kripke posets equals `{K | K.Valid A}` for some formula `A` with `A.impDepth ≤ 0` iff `𝒦`
is `≤_0`-downward closed and proper (`𝒦 ≠ Set.univ`). -/
theorem RootedKripkePoset.exists_impDepth_zero_and_mod_eq_iff [Finite P]
    {𝒦 : Set (RootedKripkePoset.{u, v} P)} :
    (∃ A : IntFormula P, A.impDepth ≤ 0 ∧ 𝒦 = {K | K.Valid A}) ↔
      RootedKripkePoset.IsDownwardClosed 0 𝒦 ∧ 𝒦 ≠ Set.univ := by
  let K₀ : RootedKripkePoset.{u, v} P :=
    { World := PUnit.{v + 1}, root := PUnit.unit, root_le' := fun _ ↦ le_rfl, val := fun _ ↦ ⊤ }
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hd, rfl⟩
    refine ⟨fun K' K hK hsub ↦ hsub.valid_of_impDepth_le hd hK, fun huniv ↦ ?_⟩
    have hval0 : K₀.Valid A := show K₀ ∈ {K : RootedKripkePoset.{u, v} P | K.Valid A} from
      huniv ▸ Set.mem_univ K₀
    obtain ⟨K₁, hK₁⟩ :=
      exists_not_valid_of_impDepth_eq_zero A (Nat.eq_zero_of_le_zero hd)
    have hsub : K₁.BoundedSubBisim 0 K₀ := fun _ hp ↦ hp.elim
    exact hK₁ (hsub.valid_of_impDepth_le hd hval0)
  · rintro ⟨hdc, hne⟩
    have hK₀ : K₀ ∉ 𝒦 := fun hmem ↦ hne (Set.eq_univ_iff_forall.mpr fun K ↦
      hdc K K₀ hmem fun _ hp ↦ hp.elim)
    let 𝒟 : Set (RootedKripkePoset.SigType P 0) := (RootedKripkePoset.sig 0) '' 𝒦
    let A : IntFormula P := RootedKripkePoset.listDisj
      ((RootedKripkePoset.finList 𝒟).map RootedKripkePoset.atomConj)
    have hdepth : A.impDepth ≤ 0 := by
      refine RootedKripkePoset.impDepth_listDisj_le fun φ hφ ↦ ?_
      rcases List.mem_map.mp hφ with ⟨s, hs, rfl⟩
      rcases (RootedKripkePoset.mem_finList_iff 𝒟 s).mp hs with ⟨K', hK', rfl⟩
      refine RootedKripkePoset.impDepth_atomConj_eq_zero
        (Set.nonempty_iff_ne_empty.mpr fun hempty ↦ hK₀ ?_)
      exact hdc K₀ K' hK'
        (RootedKripkePoset.boundedSubBisim_zero_iff_sig_subset.mpr
          (by rw [hempty]; exact Set.empty_subset _))
    refine ⟨A, hdepth, Set.ext fun K ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, A, RootedKripkePoset.valid_listDisj_iff, List.mem_map,
      exists_exists_and_eq_and, RootedKripkePoset.mem_finList_iff,
      RootedKripkePoset.valid_atomConj_iff, 𝒟, Set.mem_image]
    exact ⟨fun hK ↦ ⟨K, hK, Set.Subset.rfl⟩,
      fun ⟨K', hK', hsub⟩ ↦ hdc K K' hK'
        (RootedKripkePoset.boundedSubBisim_zero_iff_sig_subset.mpr hsub)⟩

/-- Over a finite variable type `P`, any set `S` of intuitionistic formulas of implication depth
`≤ n` admits a finite subset `F ⊆ S` representing every formula in `S` up to intuitionistic
provable bi-implication. -/
theorem exists_finset_biimp_of_impDepth_le [Finite P] (n : ℕ)
    (S : Set (IntFormula P)) (hS : ∀ φ ∈ S, φ.impDepth ≤ n) :
    ∃ F : Finset (IntFormula P), (↑F : Set (IntFormula P)) ⊆ S ∧
      ∀ φ ∈ S, ∃ ψ ∈ F, IntProvable (∅ : Set (IntFormula P)) (φ.biimp ψ) := by
  classical
  let modSig : IntFormula P → Set (RootedKripkePoset.SigType P n) :=
    fun φ ↦ {s | ∃ K : RootedKripkePoset.{u, 0} P, K.sig n = s ∧ K.Valid φ}
  let T : Finset (Set (RootedKripkePoset.SigType P n)) := (Set.toFinite (modSig '' S)).toFinset
  have hT : ∀ t : {t // t ∈ T}, ∃ ψ ∈ S, modSig ψ = t.1 := fun t ↦
    (Set.Finite.mem_toFinset _).mp t.2
  let F : Finset (IntFormula P) := T.attach.image fun t ↦ Classical.choose (hT t)
  refine ⟨F, fun ψ hψ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hψ) with ⟨t, _, rfl⟩
    exact (Classical.choose_spec (hT t)).1
  · have hmem : modSig φ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨φ, hφ, rfl⟩
    let t : {t // t ∈ T} := ⟨modSig φ, hmem⟩
    let ψ := Classical.choose (hT t)
    have hψS : ψ ∈ S := (Classical.choose_spec (hT t)).1
    have hEq : modSig ψ = modSig φ := (Classical.choose_spec (hT t)).2
    refine ⟨ψ, Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩,
      IntProvable.biimp_iff_forall_rootedKripkePoset_valid.mpr fun K ↦ ⟨fun hKφ ↦ ?_, fun hKψ ↦ ?_⟩⟩
    · rcases (hEq.symm ▸ ⟨K, rfl, hKφ⟩ : K.sig n ∈ modSig ψ) with ⟨K', hsig, hK'ψ⟩
      exact (RootedKripkePoset.boundedBisim_iff_sig_eq.mpr hsig.symm).valid_iff_of_impDepth_le
        (hS ψ hψS) |>.mpr hK'ψ
    · rcases (hEq ▸ ⟨K, rfl, hKψ⟩ : K.sig n ∈ modSig φ) with ⟨K', hsig, hK'φ⟩
      exact (RootedKripkePoset.boundedBisim_iff_sig_eq.mpr hsig.symm).valid_iff_of_impDepth_le
        (hS φ hφ) |>.mpr hK'φ

end DepthZeroAndFiniteness
end IntFormula
