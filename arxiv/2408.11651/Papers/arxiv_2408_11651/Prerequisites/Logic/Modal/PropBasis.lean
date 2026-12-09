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

public import Papers.arxiv_2408_11651.Prerequisites.Logic.Modal.BooleanOp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Propositional Formulas over Arbitrary Boolean Bases, Linearization, and Completeness

This module develops classical propositional syntax $\mathrm{PL}[F](V)$ over an arbitrary Boolean
basis `F : Set BooleanOp` and variable type `V : Type u` without decidable-equality assumptions on
`V`, covering tree complexity (`size`, `leafCount`, `depth`), variable occurrences (`vars`,
`varCount`, `varLeafCount`), renaming and simultaneous substitution (`mapVar`, `bindVar`,
`substTuple`, `castLE`), read-once linearization (`linearize`, `occVar`), valuation semantics
(`eval`, `Equiv`, `tupleVal`, `semFun`), Boole--Shannon representation
(`exists_deMorgan_semFun_eq`), and equivalence of functional and expressive completeness over
infinite variable types (`BooleanOp.isComplete_iff_isFuncComplete`).

## Main declarations

- `PropBasisFormula`, `PropBasisFormula.size`, `PropBasisFormula.leafCount`,
  `PropBasisFormula.depth`, `PropBasisFormula.vars`, `PropBasisFormula.varCount`,
  `PropBasisFormula.varLeafCount`, `PropBasisFormula.mapVar`, `PropBasisFormula.bindVar`,
  `PropBasisFormula.substTuple`, `PropBasisFormula.castLE`, `PropBasisFormula.varCount_bindVar`.
- `PropBasisFormula.linearize`, `PropBasisFormula.occVar`,
  `PropBasisFormula.mapVar_occVar_linearize`, `PropBasisFormula.varCount_linearize`,
  `PropBasisFormula.card_occVar_eq_varCount`, `PropBasisFormula.eval`, `PropBasisFormula.Equiv`,
  `PropBasisFormula.tupleVal`, `PropBasisFormula.semFun`, `PropBasisFormula.eval_eq_semFun`,
  `PropBasisFormula.semFun_eq_iff_equiv`, `PropBasisFormula.exists_deMorgan_semFun_eq`.
- `BooleanOp.IsFuncComplete`, `BooleanOp.IsComplete`, `BooleanOp.isFuncComplete_deMorganBasis`,
  `BooleanOp.isComplete_deMorganBasis`, `BooleanOp.IsComplete.mono`,
  `BooleanOp.isComplete_extDeMorganBasis`, `BooleanOp.isFuncComplete_extDeMorganBasis`,
  `BooleanOp.isComplete_iff_isFuncComplete`.
-/

@[expose] public section

universe u u₁ u₂ u₃

/-- Propositional formulas $\mathrm{PL}[F](V)$ over basis `F` and variable type `V`. -/
inductive PropBasisFormula (F : Set BooleanOp) (V : Type u) : Type u
  /-- Propositional variable $p \in V$. -/
  | var (p : V) : PropBasisFormula F V
  /-- Application $f\langle \varphi_1, \dots, \varphi_k \rangle$ of an operation $f \in F$. -/
  | app (f : BooleanOp) (hf : f ∈ F) (args : Fin f.arity → PropBasisFormula F V) :
      PropBasisFormula F V

namespace PropBasisFormula

/-- Default variable formula in `PropBasisFormula F V` when `V` is inhabited. -/
instance instInhabited (F : Set BooleanOp) (V : Type u) [Inhabited V] :
    Inhabited (PropBasisFormula F V) := ⟨.var default⟩

/-- `PropBasisFormula F V` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivial (F : Set BooleanOp) (V : Type u) [Nontrivial V] :
    Nontrivial (PropBasisFormula F V) :=
  let ⟨p, q, hpq⟩ := exists_pair_ne V; ⟨⟨.var p, .var q, fun h ↦ hpq (by injection h)⟩⟩

variable {F F₁ F₂ F₃ : Set BooleanOp} {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}

/-! ### Smart Constructors -/

/-- Nullary verum formula $\top\langle\rangle$ when `BooleanOp.verum ∈ F`. -/
def verum (h : BooleanOp.verum ∈ F) : PropBasisFormula F V :=
  .app BooleanOp.verum h (Fin.elim0 : Fin 0 → PropBasisFormula F V)

lemma verum_def (h : BooleanOp.verum ∈ F) : (verum (V := V) h) =
    .app BooleanOp.verum h (Fin.elim0 : Fin 0 → PropBasisFormula F V) := rfl

/-- Nullary falsum formula $\bot\langle\rangle$ when `BooleanOp.falsum ∈ F`. -/
def falsum (h : BooleanOp.falsum ∈ F) : PropBasisFormula F V :=
  .app BooleanOp.falsum h (Fin.elim0 : Fin 0 → PropBasisFormula F V)

lemma falsum_def (h : BooleanOp.falsum ∈ F) : (falsum (V := V) h) =
    .app BooleanOp.falsum h (Fin.elim0 : Fin 0 → PropBasisFormula F V) := rfl

/-- Unary negation formula $\lnot\langle\varphi\rangle$ when `BooleanOp.neg ∈ F`. -/
def neg (h : BooleanOp.neg ∈ F) (φ : PropBasisFormula F V) : PropBasisFormula F V :=
  .app BooleanOp.neg h (fun _ : Fin 1 ↦ φ)

lemma neg_def (h : BooleanOp.neg ∈ F) (φ : PropBasisFormula F V) :
    neg h φ = .app BooleanOp.neg h (fun _ : Fin 1 ↦ φ) := rfl

/-- Binary conjunction formula $\land\langle\varphi, \psi\rangle$ when `BooleanOp.conj ∈ F`. -/
def conj (h : BooleanOp.conj ∈ F) (φ ψ : PropBasisFormula F V) : PropBasisFormula F V :=
  .app BooleanOp.conj h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → PropBasisFormula F V)

lemma conj_def (h : BooleanOp.conj ∈ F) (φ ψ : PropBasisFormula F V) : conj h φ ψ =
    .app BooleanOp.conj h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → PropBasisFormula F V) := rfl

/-- Binary disjunction formula $\lor\langle\varphi, \psi\rangle$ when `BooleanOp.disj ∈ F`. -/
def disj (h : BooleanOp.disj ∈ F) (φ ψ : PropBasisFormula F V) : PropBasisFormula F V :=
  .app BooleanOp.disj h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → PropBasisFormula F V)

lemma disj_def (h : BooleanOp.disj ∈ F) (φ ψ : PropBasisFormula F V) : disj h φ ψ =
    .app BooleanOp.disj h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → PropBasisFormula F V) := rfl

/-- Binary bi-implication formula for `BooleanOp.biimp ∈ F`. -/
def biimp (h : BooleanOp.biimp ∈ F) (φ ψ : PropBasisFormula F V) : PropBasisFormula F V :=
  .app BooleanOp.biimp h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → PropBasisFormula F V)

lemma biimp_def (h : BooleanOp.biimp ∈ F) (φ ψ : PropBasisFormula F V) : biimp h φ ψ =
    .app BooleanOp.biimp h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → PropBasisFormula F V) := rfl

/-- Atomic application $f\langle p_1, \dots, p_k \rangle$ of $f \in F$ to a variable tuple. -/
def opTuple (f : BooleanOp) (hf : f ∈ F) (p : Fin f.arity → V) : PropBasisFormula F V :=
  .app f hf (fun i ↦ .var (p i))

lemma opTuple_def (f : BooleanOp) (hf : f ∈ F) (p : Fin f.arity → V) :
    opTuple f hf p = .app f hf (fun i ↦ .var (p i)) := rfl

/-! ### Complexity Measures and Variable Occurrences -/

/-- Syntax-tree node count $|\varphi| \in \mathbb{N}$ of a propositional formula. -/
def size : PropBasisFormula F V → ℕ | .var _ => 1 | .app _ _ args => 1 + ∑ i, (args i).size

lemma size_def (φ : PropBasisFormula F V) :
    φ.size = match φ with | .var _ => 1 | .app _ _ args => 1 + ∑ i, (args i).size := by
  cases φ <;> rfl

@[simp, grind =] theorem size_var (p : V) : (var (F := F) p).size = 1 := rfl

@[simp, grind =] theorem size_app (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) :
    (app f hf args).size = 1 + ∑ i, (args i).size := rfl

theorem size_pos (φ : PropBasisFormula F V) : 0 < φ.size := by cases φ <;> simp

theorem one_le_size (φ : PropBasisFormula F V) : 1 ≤ φ.size := φ.size_pos

@[simp] theorem size_verum (h : BooleanOp.verum ∈ F) : (verum (V := V) h).size = 1 := rfl

@[simp] theorem size_falsum (h : BooleanOp.falsum ∈ F) : (falsum (V := V) h).size = 1 := rfl

@[simp] theorem size_neg (h) (φ : PropBasisFormula F V) : (neg h φ).size = 1 + φ.size := by
  dsimp only [neg, size]; exact congrArg (1 + ·) (Fin.sum_univ_one _)

@[simp] theorem size_conj (h) (φ ψ : PropBasisFormula F V) :
    (conj h φ ψ).size = 1 + (φ.size + ψ.size) := by
  dsimp only [conj, size]; exact congrArg (1 + ·) (Fin.sum_univ_two _)

@[simp] theorem size_disj (h) (φ ψ : PropBasisFormula F V) :
    (disj h φ ψ).size = 1 + (φ.size + ψ.size) := by
  dsimp only [disj, size]; exact congrArg (1 + ·) (Fin.sum_univ_two _)

@[simp] theorem size_biimp (h) (φ ψ : PropBasisFormula F V) :
    (biimp h φ ψ).size = 1 + (φ.size + ψ.size) := by
  dsimp only [biimp, size]; exact congrArg (1 + ·) (Fin.sum_univ_two _)

@[simp] theorem size_opTuple (f : BooleanOp) (hf : f ∈ F) (p : Fin f.arity → V) :
    (opTuple f hf p).size = 1 + f.arity := by simp [opTuple_def]

/-- Total leaf count $\|\varphi\| \in \mathbb{N}$ (variable and nullary constant leaves). -/
def leafCount : PropBasisFormula F V → ℕ
  | .var _ => 1 | .app f _ args => if f.arity = 0 then 1 else ∑ i, (args i).leafCount

lemma leafCount_def (φ : PropBasisFormula F V) : φ.leafCount = match φ with
    | .var _ => 1 | .app f _ args => if f.arity = 0 then 1 else ∑ i, (args i).leafCount := by
  cases φ <;> rfl

@[simp, grind =] theorem leafCount_var (p : V) : (var (F := F) p).leafCount = 1 := rfl

@[simp, grind =] theorem leafCount_app (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) :
    (app f hf args).leafCount = if f.arity = 0 then 1 else ∑ i, (args i).leafCount := rfl

theorem one_le_leafCount (φ : PropBasisFormula F V) : 1 ≤ φ.leafCount := by
  induction φ with
  | var _ => exact le_rfl
  | app f _ args ih =>
    simp only [leafCount_app]; split_ifs with hk; · exact le_rfl
    let i₀ : Fin f.arity := ⟨0, Nat.pos_of_ne_zero hk⟩
    exact (ih i₀).trans (Finset.single_le_sum (f := fun i ↦ (args i).leafCount)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

theorem leafCount_le_size (φ : PropBasisFormula F V) : φ.leafCount ≤ φ.size := by
  induction φ with
  | var _ => exact le_rfl
  | app _ _ _ ih =>
    simp only [leafCount_app, size_app]; split_ifs
    · exact Nat.le_add_right 1 _
    · exact (Finset.sum_le_sum fun i _ ↦ ih i).trans (Nat.le_add_left _ 1)

/-- Syntax-tree height $d(\varphi) \in \mathbb{N}$, equal to `0` on variables and nullary ops. -/
def depth : PropBasisFormula F V → ℕ
  | .var _ => 0
  | .app f _ args => if f.arity = 0 then 0 else 1 + Finset.univ.sup (fun i ↦ (args i).depth)

lemma depth_def (φ : PropBasisFormula F V) : φ.depth = match φ with
    | .var _ => 0
    | .app f _ args =>
        if f.arity = 0 then 0 else 1 + Finset.univ.sup (fun i ↦ (args i).depth) := by
  cases φ <;> rfl

@[simp, grind =] theorem depth_var (p : V) : (var (F := F) p).depth = 0 := rfl

@[simp, grind =] theorem depth_app (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) : (app f hf args).depth =
    if f.arity = 0 then 0 else 1 + Finset.univ.sup (fun i ↦ (args i).depth) := rfl

theorem size_le_two_pow_depth_succ_sub_one (hF : ∀ f ∈ F, f.arity ≤ 2)
    (φ : PropBasisFormula F V) : φ.size ≤ 2 ^ (φ.depth + 1) - 1 := by
  induction φ with
  | var _ => simp
  | app f hf args ih =>
    simp only [size_app, depth_app]; split_ifs with hk
    · simp [Finset.sum_eq_zero fun i : Fin f.arity ↦ fun _ ↦ absurd i.isLt (by omega)]
    · set d := Finset.univ.sup (fun i ↦ (args i).depth)
      have hsum : (∑ i : Fin f.arity, (args i).size) ≤ f.arity * (2 ^ (d + 1) - 1) := by
        simpa [Finset.card_univ] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
          (ih i).trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
            (Nat.add_le_add_right
              (Finset.le_sup (f := fun j ↦ (args j).depth) (Finset.mem_univ i)) 1)) 1)
      have hmul := Nat.mul_le_mul_right (2 ^ (d + 1) - 1) (hF f hf)
      have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ 2 (by decide)
      have heq : 2 ^ (1 + d + 1) = 2 * 2 ^ (d + 1) := by rw [Nat.add_comm 1 d, pow_succ']
      omega

/-- Set of propositional variables $\mathrm{var}(\varphi) \subseteq V$ occurring in $\varphi$. -/
def vars : PropBasisFormula F V → Set V | .var p => {p} | .app _ _ args => ⋃ i, (args i).vars

lemma vars_def (φ : PropBasisFormula F V) :
    φ.vars = match φ with | .var p => {p} | .app _ _ args => ⋃ i, (args i).vars := by
  cases φ <;> rfl

@[simp, grind =] theorem vars_var (p : V) : (var (F := F) p).vars = {p} := rfl

@[simp, grind =] theorem vars_app (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) : (app f hf args).vars = ⋃ i, (args i).vars := rfl

theorem finite_vars (φ : PropBasisFormula F V) : φ.vars.Finite := by
  induction φ with | var p => exact Set.finite_singleton p | app _ _ _ ih =>
    exact Set.finite_iUnion ih

@[simp] theorem vars_verum (h : BooleanOp.verum ∈ F) : (verum (V := V) h).vars = ∅ := by
  dsimp only [verum, vars]; ext p
  exact ⟨fun hm ↦ Fin.elim0 (Fin.cast BooleanOp.arity_verum (Set.mem_iUnion.mp hm).choose),
    False.elim⟩

@[simp] theorem vars_falsum (h : BooleanOp.falsum ∈ F) : (falsum (V := V) h).vars = ∅ := by
  dsimp only [falsum, vars]; ext p
  exact ⟨fun hm ↦ Fin.elim0 (Fin.cast BooleanOp.arity_falsum (Set.mem_iUnion.mp hm).choose),
    False.elim⟩

@[simp] theorem vars_neg (h) (φ : PropBasisFormula F V) : (neg h φ).vars = φ.vars := by
  dsimp only [neg, vars]; ext p
  exact ⟨fun hm ↦ (Set.mem_iUnion.mp hm).choose_spec,
    fun hp ↦ Set.mem_iUnion.mpr ⟨⟨0, by simp [BooleanOp.arity_neg]⟩, hp⟩⟩

@[simp] theorem vars_conj (h) (φ ψ : PropBasisFormula F V) :
    (conj h φ ψ).vars = φ.vars ∪ ψ.vars := by
  dsimp only [conj, vars]; ext p; exact Set.mem_iUnion.trans Fin.exists_fin_two

@[simp] theorem vars_disj (h) (φ ψ : PropBasisFormula F V) :
    (disj h φ ψ).vars = φ.vars ∪ ψ.vars := by
  dsimp only [disj, vars]; ext p; exact Set.mem_iUnion.trans Fin.exists_fin_two

@[simp] theorem vars_biimp (h) (φ ψ : PropBasisFormula F V) :
    (biimp h φ ψ).vars = φ.vars ∪ ψ.vars := by
  dsimp only [biimp, vars]; ext p; exact Set.mem_iUnion.trans Fin.exists_fin_two

@[simp] theorem vars_opTuple (f : BooleanOp) (hf : f ∈ F) (p : Fin f.arity → V) :
    (opTuple f hf p).vars = Set.range p := by ext q; simp [opTuple_def, eq_comm]

/-- Number of variable-leaf occurrences $|\varphi|_p \in \mathbb{N}$ of $p \in V$ in $\varphi$. -/
noncomputable def varCount (p : V) : PropBasisFormula F V → ℕ
  | .var q => by classical exact if q = p then 1 else 0
  | .app _ _ args => ∑ i, (args i).varCount p

lemma varCount_def (p : V) (φ : PropBasisFormula F V) : φ.varCount p = match φ with
    | .var q => by classical exact if q = p then 1 else 0
    | .app _ _ args => ∑ i, (args i).varCount p := by cases φ <;> rfl

lemma varCount_var (p q : V) :
    (var (F := F) q).varCount p = (by classical exact if q = p then 1 else 0) := rfl

@[simp, grind =] theorem varCount_var_self (p : V) : (var (F := F) p).varCount p = 1 := by
  classical simp [varCount_var]

@[simp] theorem varCount_var_of_ne {p q : V} (h : q ≠ p) : (var (F := F) q).varCount p = 0 := by
  classical simp [varCount_var, h]

@[simp, grind =] theorem varCount_app (p : V) (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) :
    (app f hf args).varCount p = ∑ i, (args i).varCount p := rfl

theorem mem_vars_iff_varCount_pos {φ : PropBasisFormula F V} {p : V} :
    p ∈ φ.vars ↔ 0 < φ.varCount p := by
  induction φ with
  | var q => by_cases h : q = p <;> [subst h; skip] <;> simp [*, Ne.symm]
  | app _ _ _ ih =>
    simp only [vars_app, Set.mem_iUnion, varCount_app, Nat.pos_iff_ne_zero, ne_eq,
      Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall]
    exact exists_congr fun i ↦ (ih i).trans Nat.pos_iff_ne_zero

theorem varCount_eq_zero_iff {φ : PropBasisFormula F V} {p : V} :
    φ.varCount p = 0 ↔ p ∉ φ.vars := by
  rw [mem_vars_iff_varCount_pos, Nat.pos_iff_ne_zero, not_not]

theorem varCount_le_size (p : V) (φ : PropBasisFormula F V) : φ.varCount p ≤ φ.size := by
  induction φ with
  | var q => by_cases h : q = p <;> [subst h; skip] <;> simp [*]
  | app _ _ _ ih => exact (Finset.sum_le_sum fun i _ ↦ ih i).trans (Nat.le_add_left _ 1)

@[simp] theorem varCount_verum (p : V) (h) : (verum (F := F) h).varCount p = 0 := rfl

@[simp] theorem varCount_falsum (p : V) (h) : (falsum (F := F) h).varCount p = 0 := rfl

@[simp] theorem varCount_neg (p : V) (h) (φ : PropBasisFormula F V) :
    (neg h φ).varCount p = φ.varCount p := by dsimp only [neg, varCount]; exact Fin.sum_univ_one _

@[simp] theorem varCount_conj (p : V) (h) (φ ψ : PropBasisFormula F V) :
    (conj h φ ψ).varCount p = φ.varCount p + ψ.varCount p := by
  dsimp only [conj, varCount]; exact Fin.sum_univ_two _

@[simp] theorem varCount_disj (p : V) (h) (φ ψ : PropBasisFormula F V) :
    (disj h φ ψ).varCount p = φ.varCount p + ψ.varCount p := by
  dsimp only [disj, varCount]; exact Fin.sum_univ_two _

@[simp] theorem varCount_biimp (p : V) (h) (φ ψ : PropBasisFormula F V) :
    (biimp h φ ψ).varCount p = φ.varCount p + ψ.varCount p := by
  dsimp only [biimp, varCount]; exact Fin.sum_univ_two _

@[simp] theorem varCount_opTuple_apply {f : BooleanOp} (hf : f ∈ F) {p : Fin f.arity → V}
    (hp : Function.Injective p) (i : Fin f.arity) : (opTuple f hf p).varCount (p i) = 1 := by
  simp only [opTuple_def, varCount_app]
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ varCount_var_of_ne (hp.ne hj))
    (fun hi ↦ absurd (Finset.mem_univ i) hi), varCount_var_self]

/-- Total number of variable leaves $m(\varphi) \in \mathbb{N}$ in $\varphi$. -/
def varLeafCount : PropBasisFormula F V → ℕ
  | .var _ => 1 | .app _ _ args => ∑ i, (args i).varLeafCount

lemma varLeafCount_def (φ : PropBasisFormula F V) : φ.varLeafCount = match φ with
    | .var _ => 1 | .app _ _ args => ∑ i, (args i).varLeafCount := by cases φ <;> rfl

@[simp, grind =] theorem varLeafCount_var (p : V) : (var (F := F) p).varLeafCount = 1 := rfl

@[simp, grind =] theorem varLeafCount_app (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) :
    (app f hf args).varLeafCount = ∑ i, (args i).varLeafCount := rfl

/-! ### Variable Renaming, Simultaneous Substitution, and Basis Inclusion -/

/-- Variable renaming $\mathrm{ren}_r \colon \mathrm{PL}[F](V_1) \to \mathrm{PL}[F](V_2)$. -/
def mapVar (r : V₁ → V₂) : PropBasisFormula F V₁ → PropBasisFormula F V₂
  | .var p => .var (r p) | .app f hf args => .app f hf (fun i ↦ (args i).mapVar r)

lemma mapVar_def (r : V₁ → V₂) (φ : PropBasisFormula F V₁) : φ.mapVar r = match φ with
    | .var p => .var (r p) | .app f hf args => .app f hf (fun i ↦ (args i).mapVar r) := by
  cases φ <;> rfl

@[simp, grind =] theorem mapVar_var (r : V₁ → V₂) (p : V₁) :
    (var (F := F) p).mapVar r = .var (r p) := rfl

@[simp, grind =] theorem mapVar_app (r : V₁ → V₂) (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V₁) :
    (app f hf args).mapVar r = .app f hf (fun i ↦ (args i).mapVar r) := rfl

@[simp, grind =] theorem mapVar_id (φ : PropBasisFormula F V) : φ.mapVar id = φ := by
  induction φ <;> simp_all

@[simp, grind =] theorem mapVar_comp (r₁ : V₁ → V₂) (r₂ : V₂ → V₃) (φ : PropBasisFormula F V₁) :
    (φ.mapVar r₁).mapVar r₂ = φ.mapVar (r₂ ∘ r₁) := by
  induction φ <;> simp_all [Function.comp_apply]

theorem mapVar_congr {r₁ r₂ : V₁ → V₂} {φ : PropBasisFormula F V₁}
    (h : ∀ p ∈ φ.vars, r₁ p = r₂ p) : φ.mapVar r₁ = φ.mapVar r₂ := by
  induction φ with
  | var p => simp [h p (Set.mem_singleton p)]
  | app _ _ _ ih =>
    simp only [mapVar_app, app.injEq, heq_eq_eq, true_and]
    exact funext fun i ↦ ih i fun p hp ↦ h p (Set.mem_iUnion.mpr ⟨i, hp⟩)

@[simp, grind =] theorem size_mapVar (r : V₁ → V₂) (φ : PropBasisFormula F V₁) :
    (φ.mapVar r).size = φ.size := by induction φ <;> simp_all

@[simp, grind =] theorem leafCount_mapVar (r : V₁ → V₂) (φ : PropBasisFormula F V₁) :
    (φ.mapVar r).leafCount = φ.leafCount := by induction φ <;> simp_all

@[simp, grind =] theorem depth_mapVar (r : V₁ → V₂) (φ : PropBasisFormula F V₁) :
    (φ.mapVar r).depth = φ.depth := by induction φ <;> simp_all

@[simp, grind =] theorem varLeafCount_mapVar (r : V₁ → V₂) (φ : PropBasisFormula F V₁) :
    (φ.mapVar r).varLeafCount = φ.varLeafCount := by induction φ <;> simp_all

@[simp, grind =] theorem vars_mapVar (r : V₁ → V₂) (φ : PropBasisFormula F V₁) :
    (φ.mapVar r).vars = r '' φ.vars := by
  induction φ with | var _ => simp | app _ _ _ ih => simp [ih, Set.image_iUnion]

theorem varCount_mapVar_of_injective {r : V₁ → V₂} (hr : Function.Injective r) (p : V₁)
    (φ : PropBasisFormula F V₁) : (φ.mapVar r).varCount (r p) = φ.varCount p := by
  induction φ with
  | var q => by_cases h : q = p <;> [subst h; skip] <;> simp [*, hr.ne]
  | app _ _ _ ih => simp [ih]

/-- Simultaneous substitution $\mathrm{sub}_\sigma$ on propositional formulas. -/
def bindVar (σ : V₁ → PropBasisFormula F V₂) : PropBasisFormula F V₁ → PropBasisFormula F V₂
  | .var p => σ p | .app f hf args => .app f hf (fun i ↦ (args i).bindVar σ)

lemma bindVar_def (σ : V₁ → PropBasisFormula F V₂) (φ : PropBasisFormula F V₁) :
    φ.bindVar σ = match φ with
      | .var p => σ p | .app f hf args => .app f hf (fun i ↦ (args i).bindVar σ) := by
  cases φ <;> rfl

@[simp, grind =] theorem bindVar_var (σ : V₁ → PropBasisFormula F V₂) (p : V₁) :
    (var (F := F) p).bindVar σ = σ p := rfl

@[simp, grind =] theorem bindVar_app (σ : V₁ → PropBasisFormula F V₂) (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V₁) :
    (app f hf args).bindVar σ = .app f hf (fun i ↦ (args i).bindVar σ) := rfl

@[simp, grind =] theorem bindVar_var_left (φ : PropBasisFormula F V) :
    φ.bindVar PropBasisFormula.var = φ := by induction φ <;> simp_all

@[simp, grind =] theorem bindVar_comp (σ : V₁ → PropBasisFormula F V₂)
    (τ : V₂ → PropBasisFormula F V₃) (φ : PropBasisFormula F V₁) :
    (φ.bindVar σ).bindVar τ = φ.bindVar (fun p ↦ (σ p).bindVar τ) := by induction φ <;> simp_all

theorem bindVar_eq_mapVar (r : V₁ → V₂) (φ : PropBasisFormula F V₁) :
    φ.bindVar (fun p ↦ .var (r p)) = φ.mapVar r := by induction φ <;> simp_all

theorem bindVar_congr {σ₁ σ₂ : V₁ → PropBasisFormula F V₂} {φ : PropBasisFormula F V₁}
    (h : ∀ p ∈ φ.vars, σ₁ p = σ₂ p) : φ.bindVar σ₁ = φ.bindVar σ₂ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | app _ _ _ ih =>
    simp only [bindVar_app, app.injEq, heq_eq_eq, true_and]
    exact funext fun i ↦ ih i fun p hp ↦ h p (Set.mem_iUnion.mpr ⟨i, hp⟩)

@[simp] theorem vars_bindVar (σ : V₁ → PropBasisFormula F V₂) (φ : PropBasisFormula F V₁) :
    (φ.bindVar σ).vars = ⋃ p ∈ φ.vars, (σ p).vars := by
  induction φ with
  | var _ => simp
  | app _ _ _ ih =>
    ext q; simp only [bindVar_app, vars_app, Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, p, hp, hq⟩ ↦ ⟨p, ⟨i, hp⟩, hq⟩, fun ⟨p, ⟨i, hp⟩, hq⟩ ↦ ⟨i, p, hp, hq⟩⟩

private lemma varCount_bindVar_eq_sum_of_subset (σ : V₁ → PropBasisFormula F V₂)
    (φ : PropBasisFormula F V₁) (q : V₂) (S : Finset V₁) (hS : ∀ p ∈ φ.vars, p ∈ S) :
    (φ.bindVar σ).varCount q = ∑ p ∈ S, φ.varCount p * (σ p).varCount q := by
  induction φ with
  | var r =>
    simp only [bindVar_var]
    rw [Finset.sum_eq_single r (fun _ _ hpr ↦ by simp [Ne.symm hpr])
      (fun hr' ↦ absurd (hS r (Set.mem_singleton r)) hr')]; simp
  | app _ _ _ ih =>
    simp only [bindVar_app, varCount_app]
    simp_rw [fun i ↦ ih i fun p hp ↦ hS p (Set.mem_iUnion.mpr ⟨i, hp⟩)]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Exact occurrence-multiplicity identity for simultaneous substitution. -/
theorem varCount_bindVar (σ : V₁ → PropBasisFormula F V₂) (φ : PropBasisFormula F V₁) (q : V₂) :
    (φ.bindVar σ).varCount q =
      ∑ p ∈ φ.finite_vars.toFinset, φ.varCount p * (σ p).varCount q :=
  varCount_bindVar_eq_sum_of_subset σ φ q φ.finite_vars.toFinset fun _ hp ↦
    φ.finite_vars.mem_toFinset.mpr hp

theorem varCount_bindVar_eq_zero {σ : V₁ → PropBasisFormula F V₂} {φ : PropBasisFormula F V₁}
    {q : V₂} (h : ∀ p ∈ φ.vars, (σ p).varCount q = 0) : (φ.bindVar σ).varCount q = 0 := by
  rw [varCount_bindVar]
  exact Finset.sum_eq_zero fun p hp ↦ by rw [h p (φ.finite_vars.mem_toFinset.mp hp), mul_zero]

theorem varCount_bindVar_le_of_unique {σ : V₁ → PropBasisFormula F V₂}
    {φ : PropBasisFormula F V₁} {q : V₂} (hφ : ∀ p ∈ φ.vars, φ.varCount p ≤ 1)
    (hσ : ∀ p ∈ φ.vars, (σ p).varCount q ≤ 1)
    (huniq : ∀ p₁ ∈ φ.vars, ∀ p₂ ∈ φ.vars,
      (σ p₁).varCount q ≠ 0 → (σ p₂).varCount q ≠ 0 → p₁ = p₂) :
    (φ.bindVar σ).varCount q ≤ 1 := by
  by_cases hex : ∃ p₀ ∈ φ.vars, (σ p₀).varCount q ≠ 0
  · obtain ⟨p₀, hp₀, hq₀⟩ := hex
    rw [varCount_bindVar, Finset.sum_eq_single p₀
      (fun p hp hne ↦ by
        rw [Classical.byContradiction fun hnz ↦
          hne (huniq p (φ.finite_vars.mem_toFinset.mp hp) p₀ hp₀ hnz hq₀), mul_zero])
      (fun hno ↦ absurd (φ.finite_vars.mem_toFinset.mpr hp₀) hno)]
    exact Nat.mul_le_mul (hφ p₀ hp₀) (hσ p₀ hp₀)
  · push Not at hex; rw [varCount_bindVar_eq_zero hex]; exact Nat.zero_le 1

/-- Simultaneous tuple substitution replacing $p_j$ by $\gamma_j$ on `Set.range p`. -/
noncomputable def substTuple {k : ℕ} (ω : PropBasisFormula F V) (p : Fin k → V)
    (γ : Fin k → PropBasisFormula F V) : PropBasisFormula F V :=
  ω.bindVar (fun q ↦ by classical exact if h : ∃ j : Fin k, p j = q then γ h.choose else .var q)

lemma substTuple_def {k : ℕ} (ω : PropBasisFormula F V) (p : Fin k → V)
    (γ : Fin k → PropBasisFormula F V) : ω.substTuple p γ = ω.bindVar (fun q ↦
      by classical exact if h : ∃ j : Fin k, p j = q then γ h.choose else .var q) := rfl

@[simp] theorem substTuple_var_apply {k : ℕ} {p : Fin k → V} (hp : Function.Injective p)
    (γ : Fin k → PropBasisFormula F V) (i : Fin k) :
    (var (F := F) (p i)).substTuple p γ = γ i := by
  classical simp only [substTuple_def, bindVar_var]; split_ifs with hex
  · exact congrArg γ (hp hex.choose_spec)
  · exact absurd ⟨i, rfl⟩ hex

@[simp] theorem substTuple_var_of_notMem_range {k : ℕ} {p : Fin k → V}
    (γ : Fin k → PropBasisFormula F V) {q : V} (hq : q ∉ Set.range p) :
    (var (F := F) q).substTuple p γ = .var q := by
  classical have hno : ¬ ∃ j : Fin k, p j = q := hq; simp [substTuple_def, hno]

@[simp, grind =] theorem substTuple_app {k : ℕ} (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) (p : Fin k → V)
    (γ : Fin k → PropBasisFormula F V) :
    (app f hf args).substTuple p γ = .app f hf (fun i ↦ (args i).substTuple p γ) := rfl

@[simp] theorem substTuple_opTuple {f : BooleanOp} (hf : f ∈ F) {p : Fin f.arity → V}
    (hp : Function.Injective p) (γ : Fin f.arity → PropBasisFormula F V) :
    (opTuple f hf p).substTuple p γ = .app f hf γ := by simp [opTuple_def, hp]

/-- Basis inclusion $\iota_{F_1 \subseteq F_2}$ on propositional formulas. -/
def castLE (h : F₁ ⊆ F₂) : PropBasisFormula F₁ V → PropBasisFormula F₂ V
  | .var p => .var p | .app f hf args => .app f (h hf) (fun i ↦ (args i).castLE h)

lemma castLE_def (h : F₁ ⊆ F₂) (φ : PropBasisFormula F₁ V) : φ.castLE h = match φ with
    | .var p => .var p | .app f hf args => .app f (h hf) (fun i ↦ (args i).castLE h) := by
  cases φ <;> rfl

@[simp, grind =] theorem castLE_var (h : F₁ ⊆ F₂) (p : V) :
    (var p : PropBasisFormula F₁ V).castLE h = .var p := rfl

@[simp, grind =] theorem castLE_app (h : F₁ ⊆ F₂) (f : BooleanOp) (hf : f ∈ F₁)
    (args : Fin f.arity → PropBasisFormula F₁ V) :
    (app f hf args).castLE h = .app f (h hf) (fun i ↦ (args i).castLE h) := rfl

@[simp, grind =] theorem castLE_rfl (φ : PropBasisFormula F V) :
    φ.castLE Set.Subset.rfl = φ := by induction φ <;> simp_all

@[simp, grind =] theorem castLE_castLE (h₁₂ : F₁ ⊆ F₂) (h₂₃ : F₂ ⊆ F₃)
    (φ : PropBasisFormula F₁ V) :
    (φ.castLE h₁₂).castLE h₂₃ = φ.castLE (h₁₂.trans h₂₃) := by induction φ <;> simp_all

theorem castLE_injective (h : F₁ ⊆ F₂) : Function.Injective (castLE (V := V) h) := by
  intro φ ψ hEq; induction φ generalizing ψ with
  | var _ => cases ψ <;> simp_all
  | app _ _ args₁ ih =>
    cases ψ with | var _ => simp at hEq | app _ _ args₂ =>
      simp only [castLE_app, app.injEq] at hEq; obtain ⟨rfl, hargs⟩ := hEq
      have hfun : (fun i ↦ (args₁ i).castLE h) = (fun i ↦ (args₂ i).castLE h) := eq_of_heq hargs
      simp only [app.injEq, heq_eq_eq, true_and]; exact funext fun i ↦ ih i (congrFun hfun i)

@[simp, grind =] theorem size_castLE (h : F₁ ⊆ F₂) (φ : PropBasisFormula F₁ V) :
    (φ.castLE h).size = φ.size := by induction φ <;> simp_all

@[simp, grind =] theorem leafCount_castLE (h : F₁ ⊆ F₂) (φ : PropBasisFormula F₁ V) :
    (φ.castLE h).leafCount = φ.leafCount := by induction φ <;> simp_all

@[simp, grind =] theorem depth_castLE (h : F₁ ⊆ F₂) (φ : PropBasisFormula F₁ V) :
    (φ.castLE h).depth = φ.depth := by induction φ <;> simp_all

@[simp, grind =] theorem vars_castLE (h : F₁ ⊆ F₂) (φ : PropBasisFormula F₁ V) :
    (φ.castLE h).vars = φ.vars := by induction φ <;> simp_all

@[simp, grind =] theorem varCount_castLE (h : F₁ ⊆ F₂) (p : V) (φ : PropBasisFormula F₁ V) :
    (φ.castLE h).varCount p = φ.varCount p := by
  induction φ with | var _ => rfl | app _ _ _ ih => simp [ih]

@[simp, grind =] theorem varLeafCount_castLE (h : F₁ ⊆ F₂) (φ : PropBasisFormula F₁ V) :
    (φ.castLE h).varLeafCount = φ.varLeafCount := by induction φ <;> simp_all

theorem mapVar_castLE (h : F₁ ⊆ F₂) (r : V₁ → V₂) (φ : PropBasisFormula F₁ V₁) :
    (φ.castLE h).mapVar r = (φ.mapVar r).castLE h := by induction φ <;> simp_all

theorem bindVar_castLE (h : F₁ ⊆ F₂) (σ : V₁ → PropBasisFormula F₁ V₂)
    (φ : PropBasisFormula F₁ V₁) :
    (φ.castLE h).bindVar (fun p ↦ (σ p).castLE h) = (φ.bindVar σ).castLE h := by
  induction φ <;> simp_all

/-! ### Variable-Occurrence Linearization -/

/-- Variable-occurrence linearization $\varphi^{\mathrm{lin}}$ via `finSigmaFinEquiv`. -/
def linearize : (φ : PropBasisFormula F V) → PropBasisFormula F (Fin φ.varLeafCount)
  | .var _ => .var ⟨0, Nat.zero_lt_one⟩
  | .app f hf args => .app f hf (fun i ↦ (args i).linearize.mapVar
      (fun j ↦ finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount) ⟨i, j⟩))

lemma linearize_def (φ : PropBasisFormula F V) : φ.linearize = match φ with
    | .var _ => .var ⟨0, Nat.zero_lt_one⟩
    | .app f hf args => .app f hf (fun i ↦ (args i).linearize.mapVar
        (fun j ↦ finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount) ⟨i, j⟩)) := by
  cases φ <;> rfl

@[simp, grind =] theorem linearize_var (p : V) :
    (var (F := F) p).linearize = .var ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp, grind =] theorem linearize_app (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) : (app f hf args).linearize =
    .app f hf (fun i ↦ (args i).linearize.mapVar
      (fun j ↦ finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount) ⟨i, j⟩)) := rfl

/-- Variable-occurrence projection $\pi_\varphi \colon \mathrm{Fin}\,m(\varphi) \to V$. -/
def occVar : (φ : PropBasisFormula F V) → Fin φ.varLeafCount → V
  | .var p => fun _ ↦ p
  | .app _ _ args => fun j ↦
      let ij := (finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount)).symm j
      (args ij.1).occVar ij.2

lemma occVar_def (φ : PropBasisFormula F V) : φ.occVar = match φ with
    | .var p => fun _ ↦ p
    | .app _ _ args => fun j ↦
        let ij := (finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount)).symm j
        (args ij.1).occVar ij.2 := by cases φ <;> rfl

@[simp, grind =] theorem occVar_var (p : V) (j : Fin (var (F := F) p).varLeafCount) :
    (var (F := F) p).occVar j = p := rfl

@[simp, grind =] theorem occVar_app (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) (j : Fin (app f hf args).varLeafCount) :
    (app f hf args).occVar j =
      (args ((finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount)).symm j).1).occVar
        ((finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount)).symm j).2 := rfl

@[simp, grind =] theorem mapVar_occVar_linearize (φ : PropBasisFormula F V) :
    φ.linearize.mapVar φ.occVar = φ := by
  induction φ with
  | var _ => rfl
  | app f hf args ih =>
    dsimp only [linearize, occVar, varLeafCount, mapVar]; congr 1; funext i; rw [mapVar_comp]
    let e := finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount)
    have hcomp : ((fun j ↦ (args (e.symm j).1).occVar (e.symm j).2) ∘ fun j ↦ e ⟨i, j⟩) =
        (args i).occVar := by funext j; simp only [Function.comp_apply]; rw [e.symm_apply_apply]
    rw [hcomp, ih i]

@[simp] theorem varCount_linearize (φ : PropBasisFormula F V) (j : Fin φ.varLeafCount) :
    φ.linearize.varCount j = 1 := by
  induction φ with
  | var _ =>
    rw [(Fin.ext (Nat.lt_one_iff.mp j.isLt) : j = ⟨0, Nat.zero_lt_one⟩), linearize_var]
    exact varCount_var_self _
  | app _ _ args ih =>
    dsimp only [linearize, varLeafCount] at j ⊢; rw [varCount_app]
    let e := finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount)
    obtain ⟨⟨i₀, j₀⟩, rfl⟩ := e.surjective j; rw [Finset.sum_eq_single i₀]
    · have hinj : Function.Injective (fun l : Fin (args i₀).varLeafCount ↦ e ⟨i₀, l⟩) :=
        fun _ _ hEq ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hEq)).2
      exact (varCount_mapVar_of_injective hinj j₀ (args i₀).linearize).trans (ih i₀ j₀)
    · intro i _ hne; refine varCount_eq_zero_iff.mpr ?_; rw [vars_mapVar]
      rintro ⟨l, _, hEq⟩; exact hne (congrArg Sigma.fst (e.injective hEq))
    · exact fun hno ↦ absurd (Finset.mem_univ i₀) hno

@[simp, grind =] theorem size_linearize (φ : PropBasisFormula F V) :
    φ.linearize.size = φ.size := by induction φ <;> simp_all

@[simp, grind =] theorem leafCount_linearize (φ : PropBasisFormula F V) :
    φ.linearize.leafCount = φ.leafCount := by induction φ <;> simp_all

@[simp, grind =] theorem depth_linearize (φ : PropBasisFormula F V) :
    φ.linearize.depth = φ.depth := by induction φ <;> simp_all

/-- The fiber of `φ.occVar` over any variable `p` has cardinality equal to `φ.varCount p`. -/
theorem card_occVar_eq_varCount (φ : PropBasisFormula F V) (p : V) :
    Finset.card (α := Fin φ.varLeafCount)
      (by classical exact Finset.univ.filter (fun j ↦ φ.occVar j = p)) = φ.varCount p := by
  classical
  induction φ with
  | var q =>
    rw [← Fintype.card_subtype]; by_cases h : q = p
    · subst h; rw [varCount_var_self]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩,
        fun ⟨j, _⟩ ↦ Subtype.ext (Fin.ext (Nat.lt_one_iff.mp j.isLt))⟩
    · rw [varCount_var_of_ne h]
      have : IsEmpty {j : Fin (var (F := F) q).varLeafCount // (var q).occVar j = p} :=
        ⟨fun ⟨_, hj⟩ ↦ h hj⟩
      exact Fintype.card_eq_zero
  | app f hf args ih =>
    rw [varCount_app, ← Fintype.card_subtype]
    let e : ((i : Fin f.arity) × Fin (args i).varLeafCount) ≃ Fin (app f hf args).varLeafCount :=
      finSigmaFinEquiv (n := fun k ↦ (args k).varLeafCount)
    let evalPair (x : (i : Fin f.arity) × Fin (args i).varLeafCount) : V := (args x.1).occVar x.2
    let e₁ : {j : Fin (app f hf args).varLeafCount // (app f hf args).occVar j = p} ≃
        {x : (i : Fin f.arity) × Fin (args i).varLeafCount // evalPair x = p} :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨e x, (congrArg evalPair (e.symm_apply_apply x)).trans hx⟩
        left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x) }
    let e₂ : {x : (i : Fin f.arity) × Fin (args i).varLeafCount // evalPair x = p} ≃
        (i : Fin f.arity) × {l : Fin (args i).varLeafCount // (args i).occVar l = p} :=
      { toFun := fun ⟨⟨i, l⟩, hx⟩ ↦ ⟨i, ⟨l, hx⟩⟩, invFun := fun ⟨i, ⟨l, hx⟩⟩ ↦ ⟨⟨i, l⟩, hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.card_subtype, ih i]

/-- Fibers of `φ.occVar` over distinct variables are disjoint as sets and as `Finset`s. -/
theorem disjoint_setOf_occVar_eq (φ : PropBasisFormula F V) {p₁ p₂ : V} (hne : p₁ ≠ p₂) :
    Disjoint {j : Fin φ.varLeafCount | φ.occVar j = p₁}
      {j : Fin φ.varLeafCount | φ.occVar j = p₂} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

theorem disjoint_filter_occVar_eq (φ : PropBasisFormula F V) {p₁ p₂ : V} (hne : p₁ ≠ p₂) :
    Disjoint (α := Finset (Fin φ.varLeafCount))
      (by classical exact Finset.univ.filter (fun j ↦ φ.occVar j = p₁))
      (by classical exact Finset.univ.filter (fun j ↦ φ.occVar j = p₂)) := by
  classical exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-! ### Valuation Semantics, Equivalence, and Induced Truth Functions -/

/-- Recursive Boolean evaluation $\mathcal{I}(\varphi) \in \mathrm{Bool}$ under `I : V → Bool`. -/
def eval (I : V → Bool) : PropBasisFormula F V → Bool
  | .var p => I p | .app f _ args => f (fun i ↦ (args i).eval I)

lemma eval_def (I : V → Bool) (φ : PropBasisFormula F V) :
    φ.eval I = match φ with | .var p => I p | .app f _ args => f (fun i ↦ (args i).eval I) := by
  cases φ <;> rfl

@[simp, grind =] theorem eval_var (I : V → Bool) (p : V) : (var (F := F) p).eval I = I p := rfl

@[simp, grind =] theorem eval_app (I : V → Bool) (f : BooleanOp) (hf : f ∈ F)
    (args : Fin f.arity → PropBasisFormula F V) :
    (app f hf args).eval I = f (fun i ↦ (args i).eval I) := rfl

@[simp] theorem eval_verum (I : V → Bool) (h) : (verum (F := F) h).eval I = true := rfl

@[simp] theorem eval_falsum (I : V → Bool) (h) : (falsum (F := F) h).eval I = false := rfl

@[simp] theorem eval_neg (I : V → Bool) (h) (φ : PropBasisFormula F V) :
    (neg h φ).eval I = !(φ.eval I) := rfl

@[simp] theorem eval_conj (I : V → Bool) (h) (φ ψ : PropBasisFormula F V) :
    (conj h φ ψ).eval I = (φ.eval I && ψ.eval I) := rfl

@[simp] theorem eval_disj (I : V → Bool) (h) (φ ψ : PropBasisFormula F V) :
    (disj h φ ψ).eval I = (φ.eval I || ψ.eval I) := rfl

@[simp] theorem eval_biimp (I : V → Bool) (h) (φ ψ : PropBasisFormula F V) :
    (biimp h φ ψ).eval I = (φ.eval I == ψ.eval I) := rfl

@[simp] theorem eval_opTuple (I : V → Bool) (f : BooleanOp) (hf : f ∈ F) (p : Fin f.arity → V) :
    (opTuple f hf p).eval I = f (I ∘ p) := rfl

theorem eval_congr {I₁ I₂ : V → Bool} {φ : PropBasisFormula F V}
    (h : ∀ p ∈ φ.vars, I₁ p = I₂ p) : φ.eval I₁ = φ.eval I₂ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | app _ _ _ ih =>
    exact congrArg _ (funext fun i ↦ ih i fun p hp ↦ h p (Set.mem_iUnion.mpr ⟨i, hp⟩))

@[simp, grind =] theorem eval_mapVar (I : V₂ → Bool) (r : V₁ → V₂) (φ : PropBasisFormula F V₁) :
    (φ.mapVar r).eval I = φ.eval (I ∘ r) := by induction φ <;> simp_all [Function.comp_apply]

@[simp, grind =] theorem eval_bindVar (I : V₂ → Bool) (σ : V₁ → PropBasisFormula F V₂)
    (φ : PropBasisFormula F V₁) :
    (φ.bindVar σ).eval I = φ.eval (fun p ↦ (σ p).eval I) := by induction φ <;> simp_all

@[simp, grind =] theorem eval_castLE (I : V → Bool) (h : F₁ ⊆ F₂) (φ : PropBasisFormula F₁ V) :
    (φ.castLE h).eval I = φ.eval I := by induction φ <;> simp_all

@[simp, grind =] theorem eval_linearize (I : V → Bool) (φ : PropBasisFormula F V) :
    φ.linearize.eval (I ∘ φ.occVar) = φ.eval I := by rw [← eval_mapVar, mapVar_occVar_linearize]

/-- Logical equivalence $\varphi \equiv \psi$ across possibly distinct bases $F_1, F_2$. -/
def Equiv (φ : PropBasisFormula F₁ V) (ψ : PropBasisFormula F₂ V) : Prop :=
  ∀ I : V → Bool, φ.eval I = ψ.eval I

lemma equiv_def (φ : PropBasisFormula F₁ V) (ψ : PropBasisFormula F₂ V) :
    Equiv φ ψ = (∀ I : V → Bool, φ.eval I = ψ.eval I) := rfl

@[simp, grind =] theorem equiv_iff {φ : PropBasisFormula F₁ V} {ψ : PropBasisFormula F₂ V} :
    Equiv φ ψ ↔ ∀ I : V → Bool, φ.eval I = ψ.eval I := Iff.rfl

theorem Equiv.refl (φ : PropBasisFormula F V) : Equiv φ φ := fun _ ↦ rfl

theorem Equiv.symm {φ : PropBasisFormula F₁ V} {ψ : PropBasisFormula F₂ V} (h : Equiv φ ψ) :
    Equiv ψ φ := fun I ↦ (h I).symm

theorem Equiv.trans {φ : PropBasisFormula F₁ V} {ψ : PropBasisFormula F₂ V}
    {χ : PropBasisFormula F₃ V} (h₁ : Equiv φ ψ) (h₂ : Equiv ψ χ) : Equiv φ χ :=
  fun I ↦ (h₁ I).trans (h₂ I)

theorem Equiv.castLE_left {φ : PropBasisFormula F₁ V} {ψ : PropBasisFormula F₃ V}
    (hF : F₁ ⊆ F₂) (h : Equiv φ ψ) : Equiv (φ.castLE hF) ψ :=
  fun I ↦ (eval_castLE I hF φ).trans (h I)

theorem Equiv.castLE_right {φ : PropBasisFormula F₁ V} {ψ : PropBasisFormula F₂ V}
    (hF : F₂ ⊆ F₃) (h : Equiv φ ψ) : Equiv φ (ψ.castLE hF) :=
  fun I ↦ (h I).trans (eval_castLE I hF ψ).symm

theorem Equiv.bindVar_congr {φ : PropBasisFormula F₁ V₁} {ψ : PropBasisFormula F₂ V₁}
    {σ₁ : V₁ → PropBasisFormula F₁ V₂} {σ₂ : V₁ → PropBasisFormula F₂ V₂}
    (hφψ : Equiv φ ψ) (hσ : ∀ p, Equiv (σ₁ p) (σ₂ p)) :
    Equiv (φ.bindVar σ₁) (ψ.bindVar σ₂) := fun I ↦ by
  simp only [eval_bindVar, funext fun p ↦ hσ p I]; exact hφψ _

/-- Canonical Boolean valuation extending `a : Fin n → Bool` along `y : Fin n → V`. -/
noncomputable def tupleVal {n : ℕ} (y : Fin n → V) (a : Fin n → Bool) (q : V) : Bool :=
  by classical exact if h : ∃ i : Fin n, y i = q then a h.choose else false

lemma tupleVal_def {n : ℕ} (y : Fin n → V) (a : Fin n → Bool) : tupleVal y a =
    fun q ↦ by classical exact if h : ∃ i : Fin n, y i = q then a h.choose else false := rfl

@[simp] theorem tupleVal_apply {n : ℕ} {y : Fin n → V} (hy : Function.Injective y)
    (a : Fin n → Bool) (i : Fin n) : tupleVal y a (y i) = a i := by
  classical simp only [tupleVal]; split_ifs with hex
  · exact congrArg a (hy hex.choose_spec)
  · exact absurd ⟨i, rfl⟩ hex

@[simp] theorem tupleVal_of_notMem_range {n : ℕ} (y : Fin n → V) (a : Fin n → Bool) {q : V}
    (hq : q ∉ Set.range y) : tupleVal y a q = false := by
  classical have hno : ¬ ∃ i : Fin n, y i = q := hq; simp [tupleVal, hno]

/-- Induced $n$-ary Boolean truth function $\llbracket \varphi ; y_1, \dots, y_n \rrbracket$. -/
noncomputable def semFun {n : ℕ} (φ : PropBasisFormula F V) (y : Fin n → V)
    (a : Fin n → Bool) : Bool := φ.eval (tupleVal y a)

lemma semFun_def {n : ℕ} (φ : PropBasisFormula F V) (y : Fin n → V) :
    φ.semFun y = fun a ↦ φ.eval (tupleVal y a) := rfl

@[simp, grind =] theorem semFun_apply {n : ℕ} (φ : PropBasisFormula F V) (y : Fin n → V)
    (a : Fin n → Bool) : φ.semFun y a = φ.eval (tupleVal y a) := rfl

theorem eval_eq_semFun {n : ℕ} {φ : PropBasisFormula F V} {y : Fin n → V}
    (hy : Function.Injective y) (hvars : φ.vars ⊆ Set.range y) (I : V → Bool) :
    φ.eval I = φ.semFun y (I ∘ y) :=
  eval_congr fun _ hp ↦ by obtain ⟨i, rfl⟩ := hvars hp; simp [hy]

theorem semFun_eq_iff_equiv {n : ℕ} {φ : PropBasisFormula F₁ V} {ψ : PropBasisFormula F₂ V}
    {y : Fin n → V} (hy : Function.Injective y) (hφ : φ.vars ⊆ Set.range y)
    (hψ : ψ.vars ⊆ Set.range y) : φ.semFun y = ψ.semFun y ↔ Equiv φ ψ :=
  ⟨fun hEq I ↦ by rw [eval_eq_semFun hy hφ I, eval_eq_semFun hy hψ I, hEq],
   fun hEq ↦ funext fun a ↦ hEq (tupleVal y a)⟩

/-- Boole--Shannon representation over `BooleanOp.deMorganBasis`. -/
theorem exists_deMorgan_semFun_eq (k : ℕ) (f : (Fin k → Bool) → Bool) {y : Fin k → V}
    (hy : Function.Injective y) :
    ∃ φ : PropBasisFormula BooleanOp.deMorganBasis V,
      φ.vars ⊆ Set.range y ∧ φ.semFun y = f := by
  induction k with
  | zero =>
    cases hb : f Fin.elim0 <;>
      [exact ⟨falsum BooleanOp.falsum_mem_deMorganBasis, by simp,
        funext fun a ↦ by simp [Subsingleton.elim a Fin.elim0, hb]⟩;
       exact ⟨verum BooleanOp.verum_mem_deMorganBasis, by simp,
        funext fun a ↦ by simp [Subsingleton.elim a Fin.elim0, hb]⟩]
  | succ k ih =>
    let yInit : Fin k → V := fun i ↦ y i.castSucc
    have hyInit : Function.Injective yInit := hy.comp (Fin.castSucc_injective k)
    obtain ⟨α, hα_vars, hα_sem⟩ := ih (fun b ↦ f (Fin.snoc b true)) hyInit
    obtain ⟨β, hβ_vars, hβ_sem⟩ := ih (fun b ↦ f (Fin.snoc b false)) hyInit
    let yLast : V := y (Fin.last k)
    let φ : PropBasisFormula BooleanOp.deMorganBasis V :=
      disj BooleanOp.disj_mem_deMorganBasis (conj BooleanOp.conj_mem_deMorganBasis (.var yLast) α)
        (conj BooleanOp.conj_mem_deMorganBasis
          (neg BooleanOp.neg_mem_deMorganBasis (.var yLast)) β)
    have hSub : Set.range yInit ⊆ Set.range y := fun _ ⟨i, h⟩ ↦ ⟨i.castSucc, h⟩
    refine ⟨φ, ?_, funext fun a ↦ ?_⟩
    · simp only [φ, vars_disj, vars_conj, vars_neg, vars_var]
      exact Set.union_subset
        (Set.union_subset (Set.singleton_subset_iff.mpr ⟨Fin.last k, rfl⟩) (hα_vars.trans hSub))
        (Set.union_subset (Set.singleton_subset_iff.mpr ⟨Fin.last k, rfl⟩) (hβ_vars.trans hSub))
    · simp only [semFun_apply, φ, eval_disj, eval_conj, eval_neg, eval_var]
      have hT : tupleVal y a ∘ yInit = Fin.init a :=
        funext fun i ↦ by simp [Function.comp_apply, yInit, hy, Fin.init]
      rw [tupleVal_apply hy a (Fin.last k), eval_eq_semFun hyInit hα_vars,
        eval_eq_semFun hyInit hβ_vars, hT, hα_sem, hβ_sem]
      cases hlast : a (Fin.last k) <;> simpa [hlast] using congrArg f (Fin.snoc_init_self a)

end PropBasisFormula

namespace BooleanOp

/-! ### Functional Completeness and Expressive Completeness -/

/-- Functional completeness of a Boolean basis `G` over `V`. -/
def IsFuncComplete (V : Type u) (G : Set BooleanOp) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (f : (Fin k → Bool) → Bool) (y : Fin k → V), Function.Injective y →
    ∃ φ : PropBasisFormula G V, φ.vars ⊆ Set.range y ∧ φ.semFun y = f

lemma isFuncComplete_def (V : Type u) (G : Set BooleanOp) : IsFuncComplete V G =
    (∀ (k : ℕ), 0 < k → ∀ (f : (Fin k → Bool) → Bool) (y : Fin k → V), Function.Injective y →
      ∃ φ : PropBasisFormula G V, φ.vars ⊆ Set.range y ∧ φ.semFun y = f) := rfl

@[simp, grind =] theorem isFuncComplete_iff {V : Type u} {G : Set BooleanOp} :
    IsFuncComplete V G ↔ ∀ (k : ℕ), 0 < k → ∀ (f : (Fin k → Bool) → Bool) (y : Fin k → V),
      Function.Injective y → ∃ φ : PropBasisFormula G V, φ.vars ⊆ Set.range y ∧ φ.semFun y = f :=
  Iff.rfl

/-- Expressive completeness of a Boolean basis `G` over `V`. -/
def IsComplete (V : Type u) (G : Set BooleanOp) : Prop :=
  ∀ ψ : PropBasisFormula deMorganBasis V, ∃ φ : PropBasisFormula G V, PropBasisFormula.Equiv φ ψ

lemma isComplete_def (V : Type u) (G : Set BooleanOp) : IsComplete V G =
    (∀ ψ : PropBasisFormula deMorganBasis V,
      ∃ φ : PropBasisFormula G V, PropBasisFormula.Equiv φ ψ) := rfl

@[simp, grind =] theorem isComplete_iff {V : Type u} {G : Set BooleanOp} :
    IsComplete V G ↔ ∀ ψ : PropBasisFormula deMorganBasis V,
      ∃ φ : PropBasisFormula G V, PropBasisFormula.Equiv φ ψ := Iff.rfl

/-- Functional and expressive completeness are monotone with respect to basis inclusion. -/
theorem IsFuncComplete.mono {V : Type u} {G₁ G₂ : Set BooleanOp} (h : G₁ ⊆ G₂)
    (hG : IsFuncComplete V G₁) : IsFuncComplete V G₂ := fun k hk f y hy ↦
  let ⟨φ, hvars, hsem⟩ := hG k hk f y hy
  ⟨φ.castLE h, by simpa using hvars,
    funext fun a ↦ by simpa [PropBasisFormula.semFun_apply] using congrFun hsem a⟩

theorem IsComplete.mono {V : Type u} {G₁ G₂ : Set BooleanOp} (h : G₁ ⊆ G₂)
    (hG : IsComplete V G₁) : IsComplete V G₂ := fun ψ ↦
  let ⟨φ, hφ⟩ := hG ψ; ⟨φ.castLE h, hφ.castLE_left h⟩

/-- The De Morgan and extended De Morgan bases are functionally and expressively complete. -/
theorem isFuncComplete_deMorganBasis (V : Type u) : IsFuncComplete V deMorganBasis :=
  fun k _ f _ hy ↦ PropBasisFormula.exists_deMorgan_semFun_eq k f hy

theorem isComplete_deMorganBasis (V : Type u) : IsComplete V deMorganBasis :=
  fun ψ ↦ ⟨ψ, PropBasisFormula.Equiv.refl ψ⟩

theorem isComplete_extDeMorganBasis (V : Type u) : IsComplete V extDeMorganBasis :=
  (isComplete_deMorganBasis V).mono deMorganBasis_subset_extDeMorganBasis

theorem isFuncComplete_extDeMorganBasis (V : Type u) : IsFuncComplete V extDeMorganBasis :=
  (isFuncComplete_deMorganBasis V).mono deMorganBasis_subset_extDeMorganBasis

/-- Over any infinite variable type `V`, expressive and functional completeness coincide. -/
theorem isComplete_iff_isFuncComplete (V : Type u) [Infinite V] {G : Set BooleanOp} :
    IsComplete V G ↔ IsFuncComplete V G := by
  classical
  constructor
  · intro hComp k hk f y hy
    obtain ⟨ψ, hψ_vars, hψ_sem⟩ := PropBasisFormula.exists_deMorgan_semFun_eq k f hy
    obtain ⟨φ, hφψ⟩ := hComp ψ
    let s : V → V := fun z ↦ if z ∈ Set.range y then z else y ⟨0, hk⟩
    have hvars' : (φ.mapVar s).vars ⊆ Set.range y := by
      rw [PropBasisFormula.vars_mapVar]; rintro _ ⟨z, _, rfl⟩
      dsimp only [s]; split_ifs with hz <;> [exact hz; exact ⟨⟨0, hk⟩, rfl⟩]
    have hEquiv : PropBasisFormula.Equiv (φ.mapVar s) ψ := fun I ↦ by
      rw [PropBasisFormula.eval_mapVar, hφψ (I ∘ s)]
      refine PropBasisFormula.eval_congr fun p hp ↦ ?_
      dsimp only [Function.comp_apply, s]
      split_ifs with hp_range <;> [rfl; exact absurd (hψ_vars hp) hp_range]
    exact ⟨φ.mapVar s, hvars',
      ((PropBasisFormula.semFun_eq_iff_equiv hy hvars' hψ_vars).mpr hEquiv).trans hψ_sem⟩
  · intro hFunc ψ
    let s : Finset V := ψ.finite_vars.toFinset
    obtain ⟨v₀, _⟩ := Infinite.exists_notMem_finset s
    let t : Finset V := insert v₀ s
    let e : Fin t.card ≃ {x // x ∈ t} := (Finset.equivFin t).symm
    let y : Fin t.card → V := fun i ↦ (e i).1
    have hy : Function.Injective y := Subtype.val_injective.comp e.injective
    have hψ_vars : ψ.vars ⊆ Set.range y := fun p hp ↦
      ⟨e.symm ⟨p, Finset.mem_insert_of_mem (ψ.finite_vars.mem_toFinset.mpr hp)⟩, by simp [y]⟩
    obtain ⟨φ, hφ_vars, hφ_sem⟩ :=
      hFunc t.card (Finset.card_pos.mpr (Finset.insert_nonempty v₀ s)) (ψ.semFun y) y hy
    exact ⟨φ, (PropBasisFormula.semFun_eq_iff_equiv hy hφ_vars hψ_vars).mp hφ_sem⟩

end BooleanOp
