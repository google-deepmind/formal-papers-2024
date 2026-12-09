module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Dietrich Kuske,
   Christian Schwarz, "Boolean basis, formula size, and number of modal operators",
   arXiv:2408.11651, https://arxiv.org/abs/2408.11651v4, DOI:
   https://doi.org/10.46298/lmcs-21(3:10)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases

/-!
# Graded Finitary Boolean Operations, Canonical Bases, Local Monotonicity, and Affinity

This module develops graded finitary Boolean operations `BooleanOp` (`arity : ℕ` paired with
`toFun : (Fin arity → Bool) → Bool`), standard Boolean connectives and bases, coordinatewise and
local monotonicity, and $\mathbb{F}_2$-affinity.

## Main declarations

- `BooleanOp`: bundled graded finitary Boolean operation `(arity, toFun)` with `CoeFun`,
  `BooleanOp.instInhabited`, `BooleanOp.instNontrivial`, constructive
  `BooleanOp.instDecidableEq`, `BooleanOp.equivSigma`, `BooleanOp.finite_arity_eq`, and
  `BooleanOp.finite_arity_le`.
- `BooleanOp.falsum`, `BooleanOp.verum`, `BooleanOp.neg`, `BooleanOp.disj`, `BooleanOp.conj`,
  `BooleanOp.imp`, `BooleanOp.biimp`, `BooleanOp.xor`, `BooleanOp.nand`, `BooleanOp.nor`,
  `BooleanOp.maj`: standard Boolean connectives together with arity, evaluation, order, and
  nullary classification APIs (`BooleanOp.arity_eq_zero_iff`).
- `BooleanOp.deMorganBasis`, `BooleanOp.extDeMorganBasis`: the De Morgan basis
  `{neg, conj, disj, verum, falsum}` and its extension with `biimp`.
- `BooleanOp.IsMonotoneIn`, `BooleanOp.IsLocallyMonotone`, `BooleanOp.not_isMonotoneIn_iff`,
  `BooleanOp.isLocallyMonotone_of_arity_le_one`, `BooleanOp.not_isLocallyMonotone_iff`,
  `BooleanOp.isLocallyMonotone_of_mem_deMorganBasis`: coordinatewise and local monotonicity,
  non-monotonicity witness extraction, and separation of `deMorganBasis` from `extDeMorganBasis`.
- `BooleanOp.IsAffine`, `BooleanOp.isAffine_iff_coord_const_or_ne`, `BooleanOp.not_isAffine_iff`,
  `BooleanOp.isAffine_of_arity_le_one`, `BooleanOp.not_isAffine_of_disjoint_or`:
  $\mathbb{F}_2$-affinity, its directional derivative characterization, and disjoint-support
  disjunction non-affinity.
-/

@[expose] public section

/-- A graded finitary Boolean operation consists of an arity $k \in \mathbb{N}$ together with a
truth-table function $\mathrm{Bool}^k \to \mathrm{Bool}$. -/
@[ext]
structure BooleanOp : Type where
  /-- The arity of the Boolean operation. -/
  arity : ℕ
  /-- The underlying Boolean function on `Fin arity → Bool`. -/
  toFun : (Fin arity → Bool) → Bool

namespace BooleanOp

/-- Coercion of a `BooleanOp` to its underlying truth-table function
`(Fin f.arity → Bool) → Bool`. -/
instance instCoeFun : CoeFun BooleanOp (fun f ↦ (Fin f.arity → Bool) → Bool) :=
  ⟨BooleanOp.toFun⟩

@[simp]
lemma mk_apply (k : ℕ) (g : (Fin k → Bool) → Bool) (a : Fin k → Bool) :
    (BooleanOp.mk k g) a = g a :=
  rfl

/-- Constructive decidable equality on `BooleanOp`: compare arities first and then compare
truth tables on the finite domain `Fin k → Bool` via `Fintype.decidablePiFintype`. -/
instance instDecidableEq : DecidableEq BooleanOp := fun ⟨k, f⟩ ⟨m, g⟩ ↦
  if h : k = m then by
    subst h
    exact match @Fintype.decidablePiFintype (Fin k → Bool) (fun _ ↦ Bool) _ _ f g with
    | isTrue hp => isTrue (by subst hp; rfl)
    | isFalse hn => isFalse (by intro hEq; cases hEq; exact hn rfl)
  else isFalse (by intro hEq; cases hEq; exact h rfl)

/-- Equivalence between `BooleanOp` and the sigma type of graded truth tables
`Σ k : ℕ, (Fin k → Bool) → Bool`. -/
def equivSigma : BooleanOp ≃ (Σ k : ℕ, (Fin k → Bool) → Bool) where
  toFun f := ⟨f.arity, f.toFun⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivSigma_def :
    equivSigma = ⟨fun f ↦ ⟨f.arity, f.toFun⟩, fun p ↦ ⟨p.1, p.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =]
lemma equivSigma_apply (f : BooleanOp) : equivSigma f = ⟨f.arity, f.toFun⟩ := rfl

@[simp, grind =]
lemma equivSigma_symm_apply (p : Σ k : ℕ, (Fin k → Bool) → Bool) :
    equivSigma.symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- For every fixed arity `k`, there are only finitely many `BooleanOp`s of arity `k`. -/
theorem finite_arity_eq (k : ℕ) : {f : BooleanOp | f.arity = k}.Finite := by
  refine (Set.finite_range (BooleanOp.mk k)).subset ?_
  rintro ⟨m, g⟩ hm
  change m = k at hm
  subst hm
  exact ⟨g, rfl⟩

/-- For every arity bound `k`, there are only finitely many `BooleanOp`s of arity at most `k`. -/
theorem finite_arity_le (k : ℕ) : {f : BooleanOp | f.arity ≤ k}.Finite := by
  refine ((Set.finite_le_nat k).biUnion fun m _ ↦ finite_arity_eq m).subset ?_
  intro f hf
  exact Set.mem_biUnion hf rfl

/-! ### Standard Boolean Operations and Canonical Bases -/

/-- Nullary falsum operation `⊥` returning `false`. -/
def falsum : BooleanOp := ⟨0, fun _ ↦ false⟩

lemma falsum_def : falsum = ⟨0, fun _ ↦ false⟩ := rfl

@[simp, grind =] lemma arity_falsum : falsum.arity = 0 := rfl

@[simp, grind =] lemma falsum_apply (a : Fin 0 → Bool) : falsum a = false := rfl

/-- Nullary verum operation `⊤` returning `true`. -/
def verum : BooleanOp := ⟨0, fun _ ↦ true⟩

lemma verum_def : verum = ⟨0, fun _ ↦ true⟩ := rfl

@[simp, grind =] lemma arity_verum : verum.arity = 0 := rfl

@[simp, grind =] lemma verum_apply (a : Fin 0 → Bool) : verum a = true := rfl

private lemma ne_of_arity_ne {f g : BooleanOp} (h : f.arity ≠ g.arity) : f ≠ g :=
  fun heq ↦ h (congrArg arity heq)

private lemma ne_of_eval_ne {f g : BooleanOp} (k : ℕ) (hf : f.arity = k) (hg : g.arity = k)
    (a : Fin k → Bool) (hne : f (a ∘ Fin.cast hf) ≠ g (a ∘ Fin.cast hg)) : f ≠ g := by
  intro h; subst h; exact hne rfl

/-- `BooleanOp.verum` and `BooleanOp.falsum` are distinct nullary operations. -/
@[simp]
theorem verum_ne_falsum : verum ≠ falsum :=
  ne_of_eval_ne 0 rfl rfl Fin.elim0 (by simp)

/-- Default `Inhabited` instance on `BooleanOp`, given by `BooleanOp.falsum`. -/
instance instInhabited : Inhabited BooleanOp := ⟨falsum⟩

/-- `BooleanOp` is nontrivial, witnessed by `BooleanOp.verum ≠ BooleanOp.falsum`. -/
instance instNontrivial : Nontrivial BooleanOp := ⟨⟨verum, falsum, verum_ne_falsum⟩⟩

/-- Unary negation operation `¬`. -/
def neg : BooleanOp := ⟨1, fun a ↦ !(a 0)⟩

lemma neg_def : neg = ⟨1, fun a ↦ !(a 0)⟩ := rfl

@[simp, grind =] lemma arity_neg : neg.arity = 1 := rfl

@[simp, grind =] lemma neg_apply (a : Fin 1 → Bool) : neg a = !(a 0) := rfl

/-- Binary disjunction operation `∨`. -/
def disj : BooleanOp := ⟨2, fun a ↦ a 0 || a 1⟩

lemma disj_def : disj = ⟨2, fun a ↦ a 0 || a 1⟩ := rfl

@[simp, grind =] lemma arity_disj : disj.arity = 2 := rfl

@[simp, grind =] lemma disj_apply (a : Fin 2 → Bool) : disj a = (a 0 || a 1) := rfl

/-- Order characterization of `BooleanOp.disj` as `max (a 0) (a 1)`. -/
lemma disj_apply_eq_max (a : Fin 2 → Bool) : disj a = max (a 0) (a 1) := by
  simp only [disj_apply]; cases a 0 <;> cases a 1 <;> rfl

/-- Binary conjunction operation `∧`. -/
def conj : BooleanOp := ⟨2, fun a ↦ a 0 && a 1⟩

lemma conj_def : conj = ⟨2, fun a ↦ a 0 && a 1⟩ := rfl

@[simp, grind =] lemma arity_conj : conj.arity = 2 := rfl

@[simp, grind =] lemma conj_apply (a : Fin 2 → Bool) : conj a = (a 0 && a 1) := rfl

/-- Order characterization of `BooleanOp.conj` as `min (a 0) (a 1)`. -/
lemma conj_apply_eq_min (a : Fin 2 → Bool) : conj a = min (a 0) (a 1) := by
  simp only [conj_apply]; cases a 0 <;> cases a 1 <;> rfl

/-- Binary material implication operation `→`. -/
def imp : BooleanOp := ⟨2, fun a ↦ !(a 0) || a 1⟩

lemma imp_def : imp = ⟨2, fun a ↦ !(a 0) || a 1⟩ := rfl

@[simp, grind =] lemma arity_imp : imp.arity = 2 := rfl

@[simp, grind =] lemma imp_apply (a : Fin 2 → Bool) : imp a = (!(a 0) || a 1) := rfl

/-- Order characterization of `BooleanOp.imp` as `max (!(a 0)) (a 1)`. -/
lemma imp_apply_eq_max (a : Fin 2 → Bool) : imp a = max (!(a 0)) (a 1) := by
  simp only [imp_apply]; cases a 0 <;> cases a 1 <;> rfl

/-- Binary bi-implication operation `↔`. -/
def biimp : BooleanOp := ⟨2, fun a ↦ a 0 == a 1⟩

lemma biimp_def : biimp = ⟨2, fun a ↦ a 0 == a 1⟩ := rfl

@[simp, grind =] lemma arity_biimp : biimp.arity = 2 := rfl

@[simp, grind =] lemma biimp_apply (a : Fin 2 → Bool) : biimp a = (a 0 == a 1) := rfl

/-- Order characterization of `BooleanOp.biimp` via `max` and `min`. -/
lemma biimp_apply_eq_max_min (a : Fin 2 → Bool) :
    biimp a = max (min (a 0) (a 1)) (min (!(a 0)) (!(a 1))) := by
  simp only [biimp_apply]; cases a 0 <;> cases a 1 <;> rfl

/-- Binary exclusive disjunction operation `XOR`. -/
def xor : BooleanOp := ⟨2, fun a ↦ a 0 != a 1⟩

lemma xor_def : xor = ⟨2, fun a ↦ a 0 != a 1⟩ := rfl

@[simp, grind =] lemma arity_xor : xor.arity = 2 := rfl

@[simp, grind =] lemma xor_apply (a : Fin 2 → Bool) : xor a = (a 0 != a 1) := rfl

/-- `BooleanOp.xor` is the negation of `BooleanOp.biimp`. -/
lemma xor_apply_eq_not_biimp (a : Fin 2 → Bool) : xor a = !(biimp a) := by
  simp only [xor_apply, biimp_apply]; cases a 0 <;> cases a 1 <;> rfl

/-- Binary Sheffer stroke (`NAND`) operation. -/
def nand : BooleanOp := ⟨2, fun a ↦ !(a 0 && a 1)⟩

lemma nand_def : nand = ⟨2, fun a ↦ !(a 0 && a 1)⟩ := rfl

@[simp, grind =] lemma arity_nand : nand.arity = 2 := rfl

@[simp, grind =] lemma nand_apply (a : Fin 2 → Bool) : nand a = !(a 0 && a 1) := rfl

/-- `BooleanOp.nand` is the negation of `BooleanOp.conj`. -/
lemma nand_apply_eq_not_conj (a : Fin 2 → Bool) : nand a = !(conj a) := rfl

/-- Binary Peirce arrow (`NOR`) operation. -/
def nor : BooleanOp := ⟨2, fun a ↦ !(a 0 || a 1)⟩

lemma nor_def : nor = ⟨2, fun a ↦ !(a 0 || a 1)⟩ := rfl

@[simp, grind =] lemma arity_nor : nor.arity = 2 := rfl

@[simp, grind =] lemma nor_apply (a : Fin 2 → Bool) : nor a = !(a 0 || a 1) := rfl

/-- `BooleanOp.nor` is the negation of `BooleanOp.disj`. -/
lemma nor_apply_eq_not_disj (a : Fin 2 → Bool) : nor a = !(disj a) := rfl

/-- Ternary majority operation returning `true` iff at least two arguments are `true`. -/
def maj : BooleanOp :=
  ⟨3, fun a ↦ decide (2 ≤ (if a 0 then 1 else 0) + (if a 1 then 1 else 0) + (if a 2 then 1 else 0))⟩

lemma maj_def :
    maj = ⟨3, fun a ↦
      decide (2 ≤ (if a 0 then 1 else 0) + (if a 1 then 1 else 0) + (if a 2 then 1 else 0))⟩ :=
  rfl

@[simp, grind =] lemma arity_maj : maj.arity = 3 := rfl

@[simp, grind =]
lemma maj_apply (a : Fin 3 → Bool) :
    maj a =
      decide (2 ≤ (if a 0 then 1 else 0) + (if a 1 then 1 else 0) + (if a 2 then 1 else 0)) :=
  rfl

/-- Disjunctive characterization of `BooleanOp.maj` via pairwise conjunctions. -/
lemma maj_apply_eq_or (a : Fin 3 → Bool) :
    maj a = ((a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)) := by
  simp only [maj_apply]; cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- `BooleanOp.conj` and `BooleanOp.disj` are distinct. -/
theorem conj_ne_disj : conj ≠ disj := ne_of_eval_ne 2 rfl rfl (fun i ↦ decide (i = 0)) (by simp)

/-- `BooleanOp.biimp` and `BooleanOp.xor` are distinct. -/
theorem biimp_ne_xor : biimp ≠ xor := ne_of_eval_ne 2 rfl rfl (fun _ ↦ false) (by simp)

/-- `BooleanOp.biimp` and `BooleanOp.conj` are distinct. -/
theorem biimp_ne_conj : biimp ≠ conj := ne_of_eval_ne 2 rfl rfl (fun _ ↦ false) (by simp)

/-- `BooleanOp.biimp` and `BooleanOp.disj` are distinct. -/
theorem biimp_ne_disj : biimp ≠ disj := ne_of_eval_ne 2 rfl rfl (fun _ ↦ false) (by simp)

/-- `BooleanOp.biimp` and `BooleanOp.neg` are distinct. -/
theorem biimp_ne_neg : biimp ≠ neg := ne_of_arity_ne (by decide)

/-- `BooleanOp.biimp` and `BooleanOp.verum` are distinct. -/
theorem biimp_ne_verum : biimp ≠ verum := ne_of_arity_ne (by decide)

/-- `BooleanOp.biimp` and `BooleanOp.falsum` are distinct. -/
theorem biimp_ne_falsum : biimp ≠ falsum := ne_of_arity_ne (by decide)

/-- A Boolean operation has arity `0` if and only if it is `verum` or `falsum`. -/
theorem arity_eq_zero_iff {f : BooleanOp} : f.arity = 0 ↔ f = verum ∨ f = falsum := by
  constructor
  · intro h
    cases f with
    | mk k g =>
      dsimp at h; subst h
      cases h0 : g Fin.elim0
      · right
        refine BooleanOp.ext rfl (heq_of_eq (funext fun a ↦ ?_))
        have ha : a = Fin.elim0 := Subsingleton.elim _ _
        simpa [ha] using h0
      · left
        refine BooleanOp.ext rfl (heq_of_eq (funext fun a ↦ ?_))
        have ha : a = Fin.elim0 := Subsingleton.elim _ _
        simpa [ha] using h0
  · rintro (rfl | rfl) <;> rfl

/-- Any Boolean operation distinct from `verum` and `falsum` has positive arity. -/
theorem arity_pos_of_ne_verum_of_ne_falsum {f : BooleanOp} (hv : f ≠ verum) (hf : f ≠ falsum) :
    0 < f.arity := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  rcases arity_eq_zero_iff.mp h with rfl | rfl
  · exact hv rfl
  · exact hf rfl

/-- Any operation in a set `F` disjoint from a set `G` containing `verum` and `falsum` has
positive arity. -/
theorem arity_pos_of_disjoint {F G : Set BooleanOp} (hdisj : Disjoint F G)
    (hv : verum ∈ G) (hf : falsum ∈ G) {g : BooleanOp} (hg : g ∈ F) : 0 < g.arity := by
  have hgG : g ∉ G := Set.disjoint_left.mp hdisj hg
  exact arity_pos_of_ne_verum_of_ne_falsum (fun h ↦ hgG (h ▸ hv)) (fun h ↦ hgG (h ▸ hf))

/-- The standard De Morgan basis `{neg, conj, disj, verum, falsum}`. -/
def deMorganBasis : Set BooleanOp := {neg, conj, disj, verum, falsum}

lemma deMorganBasis_def : deMorganBasis = {neg, conj, disj, verum, falsum} := rfl

lemma mem_deMorganBasis_iff {f : BooleanOp} :
    f ∈ deMorganBasis ↔ f = neg ∨ f = conj ∨ f = disj ∨ f = verum ∨ f = falsum := Iff.rfl

@[simp] lemma neg_mem_deMorganBasis : neg ∈ deMorganBasis := by simp [deMorganBasis]

@[simp] lemma conj_mem_deMorganBasis : conj ∈ deMorganBasis := by simp [deMorganBasis]

@[simp] lemma disj_mem_deMorganBasis : disj ∈ deMorganBasis := by simp [deMorganBasis]

@[simp] lemma verum_mem_deMorganBasis : verum ∈ deMorganBasis := by simp [deMorganBasis]

@[simp] lemma falsum_mem_deMorganBasis : falsum ∈ deMorganBasis := by simp [deMorganBasis]

/-- `BooleanOp.deMorganBasis` is finite. -/
theorem finite_deMorganBasis : deMorganBasis.Finite := by
  refine Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ ?_))
  exact Set.Finite.insert _ (Set.finite_singleton _)

/-- Every operation in `BooleanOp.deMorganBasis` has arity at most `2`. -/
theorem arity_le_two_of_mem_deMorganBasis {f : BooleanOp} (hf : f ∈ deMorganBasis) :
    f.arity ≤ 2 := by
  rw [mem_deMorganBasis_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The extended De Morgan basis `deMorganBasis ∪ {biimp}`. -/
def extDeMorganBasis : Set BooleanOp := deMorganBasis ∪ {biimp}

lemma extDeMorganBasis_def : extDeMorganBasis = deMorganBasis ∪ {biimp} := rfl

lemma mem_extDeMorganBasis_iff {f : BooleanOp} :
    f ∈ extDeMorganBasis ↔ f ∈ deMorganBasis ∨ f = biimp := Iff.rfl

/-- `BooleanOp.extDeMorganBasis` is finite. -/
theorem finite_extDeMorganBasis : extDeMorganBasis.Finite :=
  finite_deMorganBasis.union (Set.finite_singleton _)

/-- `BooleanOp.deMorganBasis` is a subset of `BooleanOp.extDeMorganBasis`. -/
theorem deMorganBasis_subset_extDeMorganBasis : deMorganBasis ⊆ extDeMorganBasis :=
  Set.subset_union_left

@[simp] lemma biimp_mem_extDeMorganBasis : biimp ∈ extDeMorganBasis := Or.inr rfl

/-- `BooleanOp.biimp` does not belong to `BooleanOp.deMorganBasis`. -/
@[simp]
theorem biimp_notMem_deMorganBasis : biimp ∉ deMorganBasis := by
  rw [mem_deMorganBasis_iff]
  rintro (h | h | h | h | h)
  · exact biimp_ne_neg h
  · exact biimp_ne_conj h
  · exact biimp_ne_disj h
  · exact biimp_ne_verum h
  · exact biimp_ne_falsum h

/-- Every operation in `BooleanOp.extDeMorganBasis` has arity at most `2`. -/
theorem arity_le_two_of_mem_extDeMorganBasis {f : BooleanOp} (hf : f ∈ extDeMorganBasis) :
    f.arity ≤ 2 := by
  rcases mem_extDeMorganBasis_iff.mp hf with hf | rfl
  · exact arity_le_two_of_mem_deMorganBasis hf
  · decide

/-! ### Coordinate and Local Monotonicity -/

/-- A Boolean operation `f` is monotone in coordinate `i` if changing argument `i` from `false`
to `true` is uniformly non-decreasing or uniformly non-increasing across all assignments to the
remaining coordinates. -/
def IsMonotoneIn (f : BooleanOp) (i : Fin f.arity) : Prop :=
  (∀ a : Fin f.arity → Bool, f (Function.update a i false) ≤ f (Function.update a i true)) ∨
    (∀ a : Fin f.arity → Bool, f (Function.update a i true) ≤ f (Function.update a i false))

lemma isMonotoneIn_def (f : BooleanOp) (i : Fin f.arity) :
    f.IsMonotoneIn i =
      ((∀ a : Fin f.arity → Bool, f (Function.update a i false) ≤ f (Function.update a i true)) ∨
        (∀ a : Fin f.arity → Bool, f (Function.update a i true) ≤ f (Function.update a i false))) :=
  rfl

@[simp, grind =]
lemma isMonotoneIn_iff (f : BooleanOp) (i : Fin f.arity) :
    f.IsMonotoneIn i ↔
      (∀ a : Fin f.arity → Bool, f (Function.update a i false) ≤ f (Function.update a i true)) ∨
        (∀ a : Fin f.arity → Bool, f (Function.update a i true) ≤ f (Function.update a i false)) :=
  Iff.rfl

private lemma bool_not_le_iff {x y : Bool} : ¬ x ≤ y ↔ x = true ∧ y = false := by
  cases x <;> cases y <;> decide

/-- `f` fails to be monotone in coordinate `i` if and only if there exist witnesses `a` and `b`
on which flipping coordinate `i` from `false` to `true` strictly increases and strictly decreases
`f`, respectively. -/
theorem not_isMonotoneIn_iff {f : BooleanOp} {i : Fin f.arity} :
    ¬ f.IsMonotoneIn i ↔
      (∃ a : Fin f.arity → Bool,
          f (Function.update a i false) = false ∧ f (Function.update a i true) = true) ∧
        (∃ b : Fin f.arity → Bool,
          f (Function.update b i false) = true ∧ f (Function.update b i true) = false) := by
  rw [isMonotoneIn_iff, not_or, not_forall, not_forall]
  simp only [bool_not_le_iff]
  constructor
  · rintro ⟨⟨b, hb0, hb1⟩, ⟨a, ha0, ha1⟩⟩; exact ⟨⟨a, ha1, ha0⟩, ⟨b, hb0, hb1⟩⟩
  · rintro ⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩⟩; exact ⟨⟨b, hb0, hb1⟩, ⟨a, ha1, ha0⟩⟩

/-- A Boolean operation `f` is locally monotone if it is monotone in every coordinate `i`. -/
def IsLocallyMonotone (f : BooleanOp) : Prop :=
  ∀ i : Fin f.arity, f.IsMonotoneIn i

lemma isLocallyMonotone_def (f : BooleanOp) :
    f.IsLocallyMonotone = ∀ i : Fin f.arity, f.IsMonotoneIn i := rfl

@[simp, grind =]
lemma isLocallyMonotone_iff (f : BooleanOp) :
    f.IsLocallyMonotone ↔ ∀ i : Fin f.arity, f.IsMonotoneIn i := Iff.rfl

private lemma update_eq_const_of_arity_le_one {f : BooleanOp} (h : f.arity ≤ 1)
    (i : Fin f.arity) (a : Fin f.arity → Bool) (c : Bool) :
    Function.update a i c = fun _ ↦ c := by
  have hsub : Subsingleton (Fin f.arity) := ⟨fun x y ↦ Fin.ext (by omega)⟩
  funext j
  have hj : j = i := hsub.elim j i
  subst hj
  simp

/-- Every Boolean operation of arity at most `1` is locally monotone. -/
theorem isLocallyMonotone_of_arity_le_one {f : BooleanOp} (h : f.arity ≤ 1) :
    f.IsLocallyMonotone := by
  intro i
  rcases le_total (f fun _ ↦ false) (f fun _ ↦ true) with hle | hle
  · left; intro a; simpa [update_eq_const_of_arity_le_one h] using hle
  · right; intro a; simpa [update_eq_const_of_arity_le_one h] using hle

/-- Every non-locally-monotone Boolean operation has arity at least `2`. -/
theorem two_le_arity_of_not_isLocallyMonotone {f : BooleanOp} (h : ¬ f.IsLocallyMonotone) :
    2 ≤ f.arity := by
  by_contra hlt
  exact h (isLocallyMonotone_of_arity_le_one (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)))

/-- A Boolean operation fails to be locally monotone if and only if there exist a coordinate `i`
and contexts `a`, `b` witnessing both an increasing and a decreasing transition in `i`. -/
theorem not_isLocallyMonotone_iff {f : BooleanOp} :
    ¬ f.IsLocallyMonotone ↔
      ∃ (i : Fin f.arity) (a b : Fin f.arity → Bool),
        f (Function.update a i false) = false ∧ f (Function.update a i true) = true ∧
          f (Function.update b i false) = true ∧ f (Function.update b i true) = false := by
  rw [isLocallyMonotone_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩⟩ := not_isMonotoneIn_iff.mp hi
    exact ⟨i, a, b, ha0, ha1, hb0, hb1⟩
  · rintro ⟨i, a, b, ha0, ha1, hb0, hb1⟩
    exact ⟨i, not_isMonotoneIn_iff.mpr ⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩⟩⟩

private lemma isLocallyMonotone_mk_two (g : Bool → Bool → Bool)
    (h0 : (∀ y, g false y ≤ g true y) ∨ (∀ y, g true y ≤ g false y))
    (h1 : (∀ x, g x false ≤ g x true) ∨ (∀ x, g x true ≤ g x false)) :
    (BooleanOp.mk 2 (fun a ↦ g (a 0) (a 1))).IsLocallyMonotone := by
  intro i
  fin_cases i
  · rcases h0 with h | h
    · left; intro a; simpa using h (a 1)
    · right; intro a; simpa using h (a 1)
  · rcases h1 with h | h
    · left; intro a; simpa using h (a 0)
    · right; intro a; simpa using h (a 0)

private lemma isLocallyMonotone_mk_three (g : Bool → Bool → Bool → Bool)
    (h0 : (∀ y z, g false y z ≤ g true y z) ∨ (∀ y z, g true y z ≤ g false y z))
    (h1 : (∀ x z, g x false z ≤ g x true z) ∨ (∀ x z, g x true z ≤ g x false z))
    (h2 : (∀ x y, g x y false ≤ g x y true) ∨ (∀ x y, g x y true ≤ g x y false)) :
    (BooleanOp.mk 3 (fun a ↦ g (a 0) (a 1) (a 2))).IsLocallyMonotone := by
  intro i
  fin_cases i
  · rcases h0 with h | h
    · left; intro a; simpa using h (a 1) (a 2)
    · right; intro a; simpa using h (a 1) (a 2)
  · rcases h1 with h | h
    · left; intro a; simpa using h (a 0) (a 2)
    · right; intro a; simpa using h (a 0) (a 2)
  · rcases h2 with h | h
    · left; intro a; simpa using h (a 0) (a 1)
    · right; intro a; simpa using h (a 0) (a 1)

/-- `BooleanOp.verum` is locally monotone. -/
theorem isLocallyMonotone_verum : verum.IsLocallyMonotone :=
  isLocallyMonotone_of_arity_le_one (by decide)

/-- `BooleanOp.falsum` is locally monotone. -/
theorem isLocallyMonotone_falsum : falsum.IsLocallyMonotone :=
  isLocallyMonotone_of_arity_le_one (by decide)

/-- `BooleanOp.neg` is locally monotone. -/
theorem isLocallyMonotone_neg : neg.IsLocallyMonotone :=
  isLocallyMonotone_of_arity_le_one (by decide)

/-- `BooleanOp.conj` is locally monotone. -/
theorem isLocallyMonotone_conj : conj.IsLocallyMonotone := by
  rw [conj_def]; exact isLocallyMonotone_mk_two (· && ·) (Or.inl (by decide)) (Or.inl (by decide))

/-- `BooleanOp.disj` is locally monotone. -/
theorem isLocallyMonotone_disj : disj.IsLocallyMonotone := by
  rw [disj_def]; exact isLocallyMonotone_mk_two (· || ·) (Or.inl (by decide)) (Or.inl (by decide))

/-- `BooleanOp.imp` is locally monotone. -/
theorem isLocallyMonotone_imp : imp.IsLocallyMonotone := by
  rw [imp_def]
  exact isLocallyMonotone_mk_two (fun x y ↦ !x || y) (Or.inr (by decide)) (Or.inl (by decide))

/-- `BooleanOp.nand` is locally monotone. -/
theorem isLocallyMonotone_nand : nand.IsLocallyMonotone := by
  rw [nand_def]
  exact isLocallyMonotone_mk_two (fun x y ↦ !(x && y)) (Or.inr (by decide)) (Or.inr (by decide))

/-- `BooleanOp.nor` is locally monotone. -/
theorem isLocallyMonotone_nor : nor.IsLocallyMonotone := by
  rw [nor_def]
  exact isLocallyMonotone_mk_two (fun x y ↦ !(x || y)) (Or.inr (by decide)) (Or.inr (by decide))

/-- Ternary majority `BooleanOp.maj` is locally monotone. -/
theorem isLocallyMonotone_maj : maj.IsLocallyMonotone := by
  rw [maj_def]
  exact isLocallyMonotone_mk_three
    (fun x y z ↦ decide (2 ≤ (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0)))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))

/-- Every operation in `BooleanOp.deMorganBasis` is locally monotone. -/
theorem isLocallyMonotone_of_mem_deMorganBasis {f : BooleanOp} (hf : f ∈ deMorganBasis) :
    f.IsLocallyMonotone := by
  rw [mem_deMorganBasis_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact isLocallyMonotone_neg
  · exact isLocallyMonotone_conj
  · exact isLocallyMonotone_disj
  · exact isLocallyMonotone_verum
  · exact isLocallyMonotone_falsum

/-- `BooleanOp.biimp` is not locally monotone. -/
theorem not_isLocallyMonotone_biimp : ¬ biimp.IsLocallyMonotone := by
  rw [biimp_def, not_isLocallyMonotone_iff]
  exact ⟨0, fun _ ↦ true, fun _ ↦ false, by decide, by decide, by decide, by decide⟩

/-- `BooleanOp.xor` is not locally monotone. -/
theorem not_isLocallyMonotone_xor : ¬ xor.IsLocallyMonotone := by
  rw [xor_def, not_isLocallyMonotone_iff]
  exact ⟨0, fun _ ↦ false, fun _ ↦ true, by decide, by decide, by decide, by decide⟩

/-- `BooleanOp.xor` does not belong to `BooleanOp.deMorganBasis`. -/
@[simp]
theorem xor_notMem_deMorganBasis : xor ∉ deMorganBasis :=
  fun h ↦ not_isLocallyMonotone_xor (isLocallyMonotone_of_mem_deMorganBasis h)

/-- `BooleanOp.extDeMorganBasis` contains an operation that is not locally monotone. -/
theorem exists_mem_extDeMorganBasis_not_isLocallyMonotone :
    ∃ f ∈ extDeMorganBasis, ¬ f.IsLocallyMonotone :=
  ⟨biimp, biimp_mem_extDeMorganBasis, not_isLocallyMonotone_biimp⟩

/-! ### Affinity over $\mathbb{F}_2$ -/

/-- A Boolean operation `f` of arity $k$ is $\mathbb{F}_2$-affine if there exist coefficients
$c_0 \in \mathrm{Bool}$ and $c : \mathrm{Fin}\,k \to \mathrm{Bool}$ such that
$f(a) = \bigl(c_0 + \sum_{i=0}^{k-1} c_i a_i\bigr) \bmod 2$ for every $a : \mathrm{Fin}\,k \to
\mathrm{Bool}$. -/
def IsAffine (f : BooleanOp) : Prop :=
  ∃ (c₀ : Bool) (c : Fin f.arity → Bool), ∀ a : Fin f.arity → Bool,
    ((if c₀ then 1 else 0) +
      ∑ i : Fin f.arity, (if c i then 1 else 0) * (if a i then 1 else 0)) % 2 =
      if f a then 1 else 0

lemma isAffine_def (f : BooleanOp) :
    f.IsAffine =
      (∃ (c₀ : Bool) (c : Fin f.arity → Bool), ∀ a : Fin f.arity → Bool,
        ((if c₀ then 1 else 0) +
          ∑ i : Fin f.arity, (if c i then 1 else 0) * (if a i then 1 else 0)) % 2 =
          if f a then 1 else 0) :=
  rfl

lemma isAffine_iff (f : BooleanOp) :
    f.IsAffine ↔
      ∃ (c₀ : Bool) (c : Fin f.arity → Bool), ∀ a : Fin f.arity → Bool,
        ((if c₀ then 1 else 0) +
          ∑ i : Fin f.arity, (if c i then 1 else 0) * (if a i then 1 else 0)) % 2 =
          if f a then 1 else 0 :=
  Iff.rfl

private lemma sum_update {k : ℕ} (c a : Fin k → Bool) (i : Fin k) (b : Bool) :
    ∑ j : Fin k, (if c j then 1 else 0) * (if Function.update a i b j then 1 else 0) =
      (if c i then 1 else 0) * (if b then 1 else 0) +
        ∑ j ∈ Finset.univ.erase i, (if c j then 1 else 0) * (if a j then 1 else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma eq_of_ite_one_zero_eq {x y : Bool}
    (h : (if x then (1 : ℕ) else 0) = if y then 1 else 0) : x = y := by
  cases x <;> cases y <;> simp_all

/-- Directional derivative characterization of $\mathbb{F}_2$-affinity: a Boolean operation `f`
is affine if and only if for every coordinate `i`, flipping `i` either leaves `f` unchanged on
all inputs or flips `f` on all inputs. -/
theorem isAffine_iff_coord_const_or_ne {f : BooleanOp} :
    f.IsAffine ↔
      ∀ i : Fin f.arity,
        (∀ a : Fin f.arity → Bool, f (Function.update a i false) = f (Function.update a i true)) ∨
        (∀ a : Fin f.arity → Bool,
          f (Function.update a i false) ≠ f (Function.update a i true)) := by
  constructor
  · rintro ⟨c₀, c, hc⟩ i
    cases hci : c i
    · left; intro a
      have h0 := hc (Function.update a i false)
      have h1 := hc (Function.update a i true)
      rw [sum_update, hci] at h0 h1
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add] at h0 h1
      exact eq_of_ite_one_zero_eq (h0.symm.trans h1)
    · right; intro a hEq
      have h0 := hc (Function.update a i false)
      have h1 := hc (Function.update a i true)
      rw [sum_update, hci] at h0 h1
      simp only [↓reduceIte, Bool.false_eq_true, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h0 h1
      rw [hEq, ← h1] at h0
      omega
  · intro h
    let base : Fin f.arity → Bool := fun _ ↦ false
    let c₀ : Bool := f base
    let c : Fin f.arity → Bool :=
      fun i ↦ f (Function.update base i false) != f (Function.update base i true)
    refine ⟨c₀, c, fun a ↦ ?_⟩
    let trunc : ℕ → Fin f.arity → Bool := fun m j ↦ if (j : ℕ) < m then a j else false
    have htrunc : ∀ m ≤ f.arity,
        ((if c₀ then 1 else 0) +
          ∑ j : Fin f.arity, (if c j then 1 else 0) * (if trunc m j then 1 else 0)) % 2 =
          if f (trunc m) then 1 else 0 := by
      intro m hm
      induction m with
      | zero =>
        have hzero : trunc 0 = base := by funext j; simp [trunc, base]
        rw [hzero]
        simp only [base, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Finset.sum_const_zero,
          Nat.add_zero]
        cases hc0 : f base <;> simp [c₀, hc0]
      | succ m ih =>
        have ih' := ih (Nat.le_of_lt hm)
        let i : Fin f.arity := ⟨m, hm⟩
        by_cases hai : a i = false
        · have hsame : trunc (m + 1) = trunc m := by
            funext j
            by_cases hj : (j : ℕ) = m
            · have hji : j = i := Fin.ext hj; simp [trunc, hji, hai]
            · have hiff : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := by omega
              simp [trunc, hiff]
          rw [hsame]; exact ih'
        · have hait : a i = true := Bool.eq_true_of_not_eq_false hai
          have hupd0 : trunc m = Function.update (trunc m) i false := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [trunc, i]
            · simp [Function.update_of_ne hj]
          have hupd1 : trunc (m + 1) = Function.update (trunc m) i true := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [trunc, i, hait]
            · have hval : (j : ℕ) ≠ m := fun hjm ↦ hj (Fin.ext hjm)
              have hiff : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := by omega
              simp [trunc, Function.update_of_ne hj, hiff]
          rw [hupd1]; rw [hupd0] at ih'
          rw [sum_update c (trunc m) i false] at ih'
          rw [sum_update c (trunc m) i true]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add,
            Nat.mul_one] at ih' ⊢
          rcases h i with hconst | hne
          · have hci : c i = false := by simp [c, hconst base]
            have hfupd : f (Function.update (trunc m) i true) =
                f (Function.update (trunc m) i false) := (hconst (trunc m)).symm
            simpa [hci, hfupd] using ih'
          · have hci : c i = true := by simp [c, hne base]
            have hfne := hne (trunc m)
            simp only [hci, ↓reduceIte]
            cases hf0 : f (Function.update (trunc m) i false) <;>
              cases hf1 : f (Function.update (trunc m) i true)
            · exact False.elim (hfne (hf0.trans hf1.symm))
            · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at ih'; simp only [↓reduceIte]; omega
            · simp only [hf0, ↓reduceIte] at ih'; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · exact False.elim (hfne (hf0.trans hf1.symm))
    have hfull : trunc f.arity = a := by funext j; simp [trunc, j.isLt]
    simpa [hfull] using htrunc f.arity le_rfl

/-- Contrapositive witness extraction for non-affinity: `f` is not affine if and only if there
exist a coordinate `i` and contexts `a`, `b` where flipping coordinate `i` preserves `f` on `a`
and flips `f` on `b`. -/
theorem not_isAffine_iff {f : BooleanOp} :
    ¬ f.IsAffine ↔
      ∃ (i : Fin f.arity) (a b : Fin f.arity → Bool),
        f (Function.update a i false) = f (Function.update a i true) ∧
          f (Function.update b i false) ≠ f (Function.update b i true) := by
  rw [isAffine_iff_coord_const_or_ne]
  push Not
  constructor
  · rintro ⟨i, ⟨b, hb⟩, ⟨a, ha⟩⟩; exact ⟨i, a, b, ha, hb⟩
  · rintro ⟨i, a, b, ha, hb⟩; exact ⟨i, ⟨b, hb⟩, ⟨a, ha⟩⟩

/-- Every Boolean operation of arity at most `1` is $\mathbb{F}_2$-affine. -/
theorem isAffine_of_arity_le_one {f : BooleanOp} (h : f.arity ≤ 1) : f.IsAffine := by
  rw [isAffine_iff_coord_const_or_ne]
  intro i
  by_cases heq : f (fun _ ↦ false) = f (fun _ ↦ true)
  · left; intro a; simp only [update_eq_const_of_arity_le_one h, heq]
  · right; intro a; simp only [update_eq_const_of_arity_le_one h]; exact heq

private lemma isAffine_mk_two (g : Bool → Bool → Bool)
    (h0 : (∀ y, g false y = g true y) ∨ (∀ y, g false y ≠ g true y))
    (h1 : (∀ x, g x false = g x true) ∨ (∀ x, g x false ≠ g x true)) :
    (BooleanOp.mk 2 (fun a ↦ g (a 0) (a 1))).IsAffine := by
  rw [isAffine_iff_coord_const_or_ne]
  intro i
  fin_cases i
  · rcases h0 with h | h
    · left; intro a; simpa using h (a 1)
    · right; intro a; simpa using h (a 1)
  · rcases h1 with h | h
    · left; intro a; simpa using h (a 0)
    · right; intro a; simpa using h (a 0)

/-- `BooleanOp.verum` is $\mathbb{F}_2$-affine. -/
theorem isAffine_verum : verum.IsAffine := isAffine_of_arity_le_one (by decide)

/-- `BooleanOp.falsum` is $\mathbb{F}_2$-affine. -/
theorem isAffine_falsum : falsum.IsAffine := isAffine_of_arity_le_one (by decide)

/-- `BooleanOp.neg` is $\mathbb{F}_2$-affine. -/
theorem isAffine_neg : neg.IsAffine := isAffine_of_arity_le_one (by decide)

/-- `BooleanOp.biimp` is $\mathbb{F}_2$-affine. -/
theorem isAffine_biimp : biimp.IsAffine := by
  rw [biimp_def]; exact isAffine_mk_two (· == ·) (Or.inr (by decide)) (Or.inr (by decide))

/-- `BooleanOp.xor` is $\mathbb{F}_2$-affine. -/
theorem isAffine_xor : xor.IsAffine := by
  rw [xor_def]; exact isAffine_mk_two (· != ·) (Or.inr (by decide)) (Or.inr (by decide))

/-- Disjoint-support disjunction criterion for non-affinity (used in Pelletier–Martin
disjunction synthesis): if `g : (Fin k → Bool) → Bool` agrees with binary disjunction on the
indicators of two disjoint subsets `S₁, S₂ : Finset (Fin k)`, then `BooleanOp.mk k g` is not
$\mathbb{F}_2$-affine. -/
theorem not_isAffine_of_disjoint_or {k : ℕ} {S₁ S₂ : Finset (Fin k)} (hdisj : Disjoint S₁ S₂)
    (g : (Fin k → Bool) → Bool)
    (h00 : g (fun _ ↦ false) = false)
    (h10 : g (fun i ↦ decide (i ∈ S₁)) = true)
    (h01 : g (fun i ↦ decide (i ∈ S₂)) = true)
    (h11 : g (fun i ↦ decide (i ∈ S₁ ∪ S₂)) = true) :
    ¬ (BooleanOp.mk k g).IsAffine := by
  rintro ⟨c₀, c, hc⟩
  have hzero := hc (fun _ ↦ false)
  simp only [h00, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Finset.sum_const_zero,
    Nat.add_zero] at hzero
  have hc0 : c₀ = false := by
    cases c₀
    · rfl
    · simp at hzero
  have hsum_ind : ∀ S : Finset (Fin k),
      (∑ i : Fin k, (if c i then 1 else 0) * (if decide (i ∈ S) then 1 else 0)) =
        ∑ i ∈ S, (if c i then 1 else 0) := by
    intro S
    calc
      ∑ i : Fin k, (if c i then 1 else 0) * (if decide (i ∈ S) then 1 else 0)
          = ∑ i : Fin k, (if i ∈ S then (if c i then 1 else 0) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S <;> simp [hi]
      _ = ∑ i ∈ S, (if c i then 1 else 0) := by
        simp [Finset.sum_ite_mem_eq]
  have h1 := hc (fun i ↦ decide (i ∈ S₁))
  have h2 := hc (fun i ↦ decide (i ∈ S₂))
  have h12 := hc (fun i ↦ decide (i ∈ S₁ ∪ S₂))
  simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, h10, h01, h11] at h1 h2 h12
  rw [hsum_ind S₁] at h1
  rw [hsum_ind S₂] at h2
  rw [hsum_ind (S₁ ∪ S₂), Finset.sum_union hdisj] at h12
  omega

/-- `BooleanOp.disj` is not $\mathbb{F}_2$-affine. -/
theorem not_isAffine_disj : ¬ disj.IsAffine := by
  rw [disj_def]
  exact not_isAffine_of_disjoint_or (S₁ := {0}) (S₂ := {1}) (by decide)
    (fun a ↦ a 0 || a 1) rfl rfl rfl rfl

/-- `BooleanOp.conj` is not $\mathbb{F}_2$-affine. -/
theorem not_isAffine_conj : ¬ conj.IsAffine := by
  rw [conj_def, not_isAffine_iff]
  exact ⟨0, fun _ ↦ false, fun _ ↦ true, by decide, by decide⟩

end BooleanOp
