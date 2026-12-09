/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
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

public import PaperLib.Logic.Modal.Defs
public import Papers.arxiv_2408_11651.Prerequisites.Logic.Modal.PropBasis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# Unimodal Formulas over Arbitrary Boolean Bases and Pointed Kripke Semantics

This module develops unimodal formulas `ModalBasisFormula` over an arbitrary Boolean
basis `F : Set BooleanOp` and variable type `V : Type u` without decidable-equality assumptions,
complexity measures, template substitution bounds, pointed Kripke semantics
`PointedKripke` over classes `K`, `T`, and `S5`, bounded-morphism invariance,
compatibility with `ModalFormula`, and $\mathrm{S5}$ unary prefix depth reduction. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

- `ModalBasisFormula`: $\mathrm{ML}[F](V)$ syntax, smart constructors, complexity measures
  (`size`, `diaCount`, `leafCount`, `depth`, `vars`, `varCount`), substitutions (`ofProp`,
  `mapVar`, `bindVar`, `substSingle`, `substTemplate`, `castLE`), and `ModalFormula` bridges.
- `PointedKripke`: structures $(W, R, V, \iota)$, re-pointing (`withInit`, `withVal`),
  `SatisfiesAt`, `Models`, classes (`classK`, `classT`, `classS5`), and `EquivIn`/`IsWorldClosed`.

## Main results

- `ModalBasisFormula.diaCount_add_leafCount_le_size`,
  `ModalBasisFormula.size_le_two_pow_depth_succ_sub_one`: structural complexity bounds.
- `ModalBasisFormula.size_substSingle_eq`,
  `ModalBasisFormula.size_substTemplate_le`: single- and template-substitution bounds.
- `SetRel.IsBoundedMorphism.satisfiesAt_iff`: bounded-morphism invariance.
- `PointedKripke.satisfiesAt_iff_toModalFormula`,
  `PointedKripke.satisfies_iff_ofModalFormula`: compatibility with `ModalFormula`.
- `PointedKripke.satisfiesAt_dia_iff_of_mem_rel`,
  `ModalBasisFormula.exists_equivIn_classS5_depth_le_three`: $\mathrm{S5}$ invariance and
  prefix reduction to depth at most $3$.

## References

* [P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*][blackburn_rijke_venema_2001] (2001),
  Cambridge University Press, Ch. 1–2, doi:10.1017/CBO9781107050884.
* [A. Chagrov and M. Zakharyaschev, *Modal Logic*][chagrov_zakharyaschev_1997] (1997),
  Oxford Logic Guides 35, Clarendon Press, Ch. 3–4, doi:10.1093/oso/9780198537793.001.0001.
* [Y. Crama and P. L. Hammer, *Boolean Functions*][crama_hammer_2011] (2011), Cambridge University
  Press, Ch. 1, doi:10.1017/CBO9780511852008.

## Tags

modal logic, Boolean basis, Kripke semantics, bounded morphism, S5, prefix reduction
-/

public section

section Syntax
universe u u₁ u₂ u₃

/-- Unimodal formulas $\mathrm{ML}[F](V)$ over Boolean basis `F` and variable type `V`. -/
inductive ModalBasisFormula (F : Set BooleanOp) (V : Type u) : Type u
  /-- Propositional variable $p \in V$. -/
  | var (p : V) : ModalBasisFormula F V
  /-- Operation $f\langle \varphi_1, \dots, \varphi_k \rangle$ for $f \in F$. -/
  | app (f : BooleanOp) (hf : f ∈ F) (args : Fin f.arity → ModalBasisFormula F V) :
      ModalBasisFormula F V
  /-- Existential modal operator $\Diamond \varphi$. -/
  | dia (φ : ModalBasisFormula F V) : ModalBasisFormula F V

namespace ModalBasisFormula

/-- Default variable formula in `ModalBasisFormula F V` when `V` is inhabited. -/
instance instInhabited (F : Set BooleanOp) (V : Type u) [Inhabited V] :
    Inhabited (ModalBasisFormula F V) := ⟨.var default⟩

/-- Variables and diamond formulas are distinct constructors in `ModalBasisFormula`. -/
theorem var_ne_dia {F : Set BooleanOp} {V : Type u} (p : V) (φ : ModalBasisFormula F V) :
    var p ≠ dia φ := by rintro ⟨⟩

/-- `ModalBasisFormula F V` is nontrivial whenever `V` is nonempty (`p ≠ ◇p`). -/
instance instNontrivial (F : Set BooleanOp) (V : Type u) [Nonempty V] :
    Nontrivial (ModalBasisFormula F V) :=
  let ⟨p⟩ := ‹Nonempty V›; ⟨⟨.var p, .dia (.var p), var_ne_dia p (.var p)⟩⟩

variable {F F₁ F₂ F₃ G : Set BooleanOp} {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}

/-- Nullary verum formula $\top\langle\rangle$ when `BooleanOp.verum ∈ F`. -/
@[expose] def verum (h : BooleanOp.verum ∈ F) : ModalBasisFormula F V :=
  .app BooleanOp.verum h Fin.elim0

/-- Nullary falsum formula $\bot\langle\rangle$ when `BooleanOp.falsum ∈ F`. -/
@[expose] def falsum (h : BooleanOp.falsum ∈ F) : ModalBasisFormula F V :=
  .app BooleanOp.falsum h Fin.elim0

/-- Unary negation formula $\lnot\langle\varphi\rangle$ when `BooleanOp.neg ∈ F`. -/
@[expose] def neg (h : BooleanOp.neg ∈ F) (φ : ModalBasisFormula F V) : ModalBasisFormula F V :=
  .app BooleanOp.neg h (fun _ : Fin 1 ↦ φ)

/-- Binary conjunction formula $\land\langle\varphi, \psi\rangle$ when `BooleanOp.conj ∈ F`. -/
@[expose] def conj (h : BooleanOp.conj ∈ F) (φ ψ : ModalBasisFormula F V) :
    ModalBasisFormula F V :=
  .app BooleanOp.conj h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → ModalBasisFormula F V)

/-- Binary disjunction formula $\lor\langle\varphi, \psi\rangle$ when `BooleanOp.disj ∈ F`. -/
@[expose] def disj (h : BooleanOp.disj ∈ F) (φ ψ : ModalBasisFormula F V) :
    ModalBasisFormula F V :=
  .app BooleanOp.disj h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → ModalBasisFormula F V)

/-- Binary bi-implication formula $\leftrightarrow\langle\varphi, \psi\rangle$ for `biimp ∈ F`. -/
@[expose] def biimp (h : BooleanOp.biimp ∈ F) (φ ψ : ModalBasisFormula F V) :
    ModalBasisFormula F V :=
  .app BooleanOp.biimp h (Fin.cons φ (fun _ : Fin 1 ↦ ψ) : Fin 2 → ModalBasisFormula F V)

/-- Right-associated disjunction over a list, defaulting to `falsum hv` on `[]`. -/
@[expose] def disjList (hv : BooleanOp.falsum ∈ F) (hd : BooleanOp.disj ∈ F) :
    List (ModalBasisFormula F V) → ModalBasisFormula F V
  | [] => falsum hv
  | φ :: l => disj hd φ (disjList hv hd l)

@[simp, grind =] theorem disjList_nil (hv : BooleanOp.falsum ∈ F) (hd : BooleanOp.disj ∈ F) :
    disjList (V := V) hv hd [] = falsum hv := rfl

@[simp, grind =] theorem disjList_cons (hv : BooleanOp.falsum ∈ F) (hd : BooleanOp.disj ∈ F)
    (φ : ModalBasisFormula F V) (l : List (ModalBasisFormula F V)) :
    disjList hv hd (φ :: l) = disj hd φ (disjList hv hd l) := rfl

/-- Syntax-tree node count $|\varphi| \in \mathbb{N}$ of a unimodal formula. -/
@[expose] def size : ModalBasisFormula F V → ℕ
  | .var _ => 1
  | .app _ _ args => 1 + ∑ i, (args i).size
  | .dia φ => 1 + φ.size

@[simp, grind =] theorem size_var (p : V) : (var (F := F) p).size = 1 := rfl

@[simp, grind =] theorem size_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) : (app f hf a).size = 1 + ∑ i, (a i).size := rfl

@[simp, grind =] theorem size_dia (φ : ModalBasisFormula F V) : (dia φ).size = 1 + φ.size := rfl

/-- Every unimodal formula has strictly positive syntax-tree size. -/
theorem size_pos (φ : ModalBasisFormula F V) : 0 < φ.size := by cases φ <;> simp

/-- Every unimodal formula has syntax-tree size at least `1`. -/
theorem one_le_size (φ : ModalBasisFormula F V) : 1 ≤ φ.size := φ.size_pos

@[simp] theorem size_verum (h) : (verum (F := F) (V := V) h).size = 1 := rfl

@[simp] theorem size_falsum (h) : (falsum (F := F) (V := V) h).size = 1 := rfl

@[simp] theorem size_neg (h) (φ : ModalBasisFormula F V) : (neg h φ).size = 1 + φ.size :=
  congrArg (1 + ·) (Fin.sum_univ_one _)

@[simp] theorem size_conj (h) (φ ψ : ModalBasisFormula F V) :
    (conj h φ ψ).size = 1 + (φ.size + ψ.size) := congrArg (1 + ·) (Fin.sum_univ_two _)

@[simp] theorem size_disj (h) (φ ψ : ModalBasisFormula F V) :
    (disj h φ ψ).size = 1 + (φ.size + ψ.size) := congrArg (1 + ·) (Fin.sum_univ_two _)

@[simp] theorem size_biimp (h) (φ ψ : ModalBasisFormula F V) :
    (biimp h φ ψ).size = 1 + (φ.size + ψ.size) := congrArg (1 + ·) (Fin.sum_univ_two _)

/-- Number of $\Diamond$-occurrences $|\varphi|_\Diamond \in \mathbb{N}$ in $\varphi$. -/
@[expose] def diaCount : ModalBasisFormula F V → ℕ
  | .var _ => 0
  | .app _ _ args => ∑ i, (args i).diaCount
  | .dia φ => 1 + φ.diaCount

@[simp, grind =] theorem diaCount_var (p : V) : (var (F := F) p).diaCount = 0 := rfl

@[simp, grind =] theorem diaCount_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) : (app f hf a).diaCount = ∑ i, (a i).diaCount := rfl

@[simp, grind =] theorem diaCount_dia (φ : ModalBasisFormula F V) :
    (dia φ).diaCount = 1 + φ.diaCount := rfl

@[simp] theorem diaCount_verum (h) : (verum (F := F) (V := V) h).diaCount = 0 := rfl

@[simp] theorem diaCount_falsum (h) : (falsum (F := F) (V := V) h).diaCount = 0 := rfl

@[simp] theorem diaCount_neg (h) (φ : ModalBasisFormula F V) : (neg h φ).diaCount = φ.diaCount :=
  Fin.sum_univ_one _

@[simp] theorem diaCount_conj (h) (φ ψ : ModalBasisFormula F V) :
    (conj h φ ψ).diaCount = φ.diaCount + ψ.diaCount := Fin.sum_univ_two _

@[simp] theorem diaCount_disj (h) (φ ψ : ModalBasisFormula F V) :
    (disj h φ ψ).diaCount = φ.diaCount + ψ.diaCount := Fin.sum_univ_two _

@[simp] theorem diaCount_biimp (h) (φ ψ : ModalBasisFormula F V) :
    (biimp h φ ψ).diaCount = φ.diaCount + ψ.diaCount := Fin.sum_univ_two _

/-- The $\Diamond$-count of a list disjunction equals the sum of the constituent counts. -/
theorem diaCount_disjList_eq_sum (hv : BooleanOp.falsum ∈ F) (hd : BooleanOp.disj ∈ F)
    (l : List (ModalBasisFormula F V)) : (disjList hv hd l).diaCount = (l.map diaCount).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Total leaf count (norm) $\|\varphi\| \in \mathbb{N}$ of a unimodal formula. -/
@[expose] def leafCount : ModalBasisFormula F V → ℕ
  | .var _ => 1
  | .dia φ => φ.leafCount
  | .app f _ args => if f.arity = 0 then 1 else ∑ i, (args i).leafCount

@[simp, grind =] theorem leafCount_var (p : V) : (var (F := F) p).leafCount = 1 := rfl

@[simp, grind =] theorem leafCount_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) :
    (app f hf a).leafCount = if f.arity = 0 then 1 else ∑ i, (a i).leafCount := rfl

@[simp, grind =] theorem leafCount_dia (φ : ModalBasisFormula F V) :
    (dia φ).leafCount = φ.leafCount := rfl

@[simp] theorem leafCount_verum (h) : (verum (F := F) (V := V) h).leafCount = 1 := rfl

@[simp] theorem leafCount_falsum (h) : (falsum (F := F) (V := V) h).leafCount = 1 := rfl

private lemma leaf_nz {f : BooleanOp} {hf : f ∈ F} (h0 : f.arity ≠ 0) (a) :
    (app f hf a : ModalBasisFormula F V).leafCount = ∑ i, (a i).leafCount :=
  ite_eq_right_iff.mpr (absurd · h0)

@[simp] theorem leafCount_neg (h) (φ : ModalBasisFormula F V) :
    (neg h φ).leafCount = φ.leafCount :=
  (leaf_nz (ne_of_eq_of_ne BooleanOp.arity_neg (by decide)) _).trans (Fin.sum_univ_one _)

@[simp] theorem leafCount_conj (h) (φ ψ : ModalBasisFormula F V) :
    (conj h φ ψ).leafCount = φ.leafCount + ψ.leafCount :=
  (leaf_nz (ne_of_eq_of_ne BooleanOp.arity_conj (by decide)) _).trans (Fin.sum_univ_two _)

@[simp] theorem leafCount_disj (h) (φ ψ : ModalBasisFormula F V) :
    (disj h φ ψ).leafCount = φ.leafCount + ψ.leafCount :=
  (leaf_nz (ne_of_eq_of_ne BooleanOp.arity_disj (by decide)) _).trans (Fin.sum_univ_two _)

@[simp] theorem leafCount_biimp (h) (φ ψ : ModalBasisFormula F V) :
    (biimp h φ ψ).leafCount = φ.leafCount + ψ.leafCount :=
  (leaf_nz (ne_of_eq_of_ne BooleanOp.arity_biimp (by decide)) _).trans (Fin.sum_univ_two _)

/-- Syntax-tree height $d(\varphi) \in \mathbb{N}$, equal to `0` on variables and nullary ops. -/
@[expose] def depth : ModalBasisFormula F V → ℕ
  | .var _ => 0
  | .dia φ => 1 + φ.depth
  | .app f _ args => if f.arity = 0 then 0 else 1 + Finset.univ.sup (fun i ↦ (args i).depth)

@[simp, grind =] theorem depth_var (p : V) : (var (F := F) p).depth = 0 := rfl

@[simp, grind =] theorem depth_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) : (app f hf a).depth =
      if f.arity = 0 then 0 else 1 + Finset.univ.sup (fun i ↦ (a i).depth) := rfl

@[simp, grind =] theorem depth_dia (φ : ModalBasisFormula F V) :
    (dia φ).depth = 1 + φ.depth := rfl

@[simp] theorem depth_verum (h) : (verum (F := F) (V := V) h).depth = 0 := rfl

@[simp] theorem depth_falsum (h) : (falsum (F := F) (V := V) h).depth = 0 := rfl

private lemma sup_fin1 (f : Fin 1 → ℕ) : Finset.univ.sup f = f 0 := by
  rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.sup_singleton]

private lemma sup_fin2 (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sup_insert,
    Finset.sup_singleton]

@[simp] theorem depth_neg (h) (φ : ModalBasisFormula F V) : (neg h φ).depth = 1 + φ.depth :=
  congrArg (1 + ·) (sup_fin1 _)

@[simp] theorem depth_conj (h) (φ ψ : ModalBasisFormula F V) :
    (conj h φ ψ).depth = 1 + max φ.depth ψ.depth := congrArg (1 + ·) (sup_fin2 _)

@[simp] theorem depth_disj (h) (φ ψ : ModalBasisFormula F V) :
    (disj h φ ψ).depth = 1 + max φ.depth ψ.depth := congrArg (1 + ·) (sup_fin2 _)

@[simp] theorem depth_biimp (h) (φ ψ : ModalBasisFormula F V) :
    (biimp h φ ψ).depth = 1 + max φ.depth ψ.depth := congrArg (1 + ·) (sup_fin2 _)

/-- Set of propositional variables $\mathrm{var}(\varphi) \subseteq V$ occurring in $\varphi$. -/
@[expose] def vars : ModalBasisFormula F V → Set V
  | .var p => {p}
  | .app _ _ args => ⋃ i, (args i).vars
  | .dia φ => φ.vars

@[simp, grind =] theorem vars_var (p : V) : (var (F := F) p).vars = {p} := rfl

@[simp, grind =] theorem vars_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) : (app f hf a).vars = ⋃ i, (a i).vars := rfl

@[simp, grind =] theorem vars_dia (φ : ModalBasisFormula F V) : (dia φ).vars = φ.vars := rfl

/-- Every unimodal formula mentions only finitely many propositional variables. -/
theorem finite_vars (φ : ModalBasisFormula F V) : φ.vars.Finite := by
  induction φ with
  | var p => exact Set.finite_singleton p
  | app _ _ _ ih => exact Set.finite_iUnion ih
  | dia _ ih => exact ih

@[simp] theorem vars_verum (h) : (verum (F := F) (V := V) h).vars = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hm ↦
    Fin.elim0 (Fin.cast BooleanOp.arity_verum (Set.mem_iUnion.mp hm).choose)

@[simp] theorem vars_falsum (h) : (falsum (F := F) (V := V) h).vars = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hm ↦
    Fin.elim0 (Fin.cast BooleanOp.arity_falsum (Set.mem_iUnion.mp hm).choose)

@[simp] theorem vars_neg (h) (φ : ModalBasisFormula F V) : (neg h φ).vars = φ.vars :=
  Set.ext fun _ ↦ ⟨fun hm ↦ (Set.mem_iUnion.mp hm).choose_spec,
    fun hp ↦ Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, hp⟩⟩

@[simp] theorem vars_conj (h) (φ ψ : ModalBasisFormula F V) :
    (conj h φ ψ).vars = φ.vars ∪ ψ.vars := Set.ext fun _ ↦ Set.mem_iUnion.trans Fin.exists_fin_two

@[simp] theorem vars_disj (h) (φ ψ : ModalBasisFormula F V) :
    (disj h φ ψ).vars = φ.vars ∪ ψ.vars := Set.ext fun _ ↦ Set.mem_iUnion.trans Fin.exists_fin_two

@[simp] theorem vars_biimp (h) (φ ψ : ModalBasisFormula F V) :
    (biimp h φ ψ).vars = φ.vars ∪ ψ.vars :=
  Set.ext fun _ ↦ Set.mem_iUnion.trans Fin.exists_fin_two

/-- Number of variable-leaf occurrences $|\varphi|_p \in \mathbb{N}$ of $p \in V$ in $\varphi$. -/
@[expose] noncomputable def varCount (p : V) : ModalBasisFormula F V → ℕ
  | .var q => by classical exact if q = p then 1 else 0
  | .app _ _ args => ∑ i, (args i).varCount p
  | .dia φ => φ.varCount p

@[simp, grind =] theorem varCount_var_self (p : V) : (var (F := F) p).varCount p = 1 := by
  classical simp [varCount]

@[simp] theorem varCount_var_of_ne {p q : V} (h : q ≠ p) : (var (F := F) q).varCount p = 0 := by
  classical simp [varCount, h]

@[simp, grind =] theorem varCount_app (p : V) (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) : (app f hf a).varCount p = ∑ i, (a i).varCount p :=
  rfl

@[simp, grind =] theorem varCount_dia (p : V) (φ : ModalBasisFormula F V) :
    (dia φ).varCount p = φ.varCount p := rfl

/-- A variable occurs in `φ` if and only if its leaf-occurrence count is positive. -/
theorem mem_vars_iff_varCount_pos {φ : ModalBasisFormula F V} {p : V} :
    p ∈ φ.vars ↔ 0 < φ.varCount p := by
  induction φ with
  | var q => by_cases h : q = p <;> [subst h; skip] <;> simp [*, Ne.symm]
  | app _ _ _ ih =>
    simp only [vars_app, Set.mem_iUnion, varCount_app, Nat.pos_iff_ne_zero, ne_eq,
      Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall]
    exact exists_congr fun i ↦ (ih i).trans Nat.pos_iff_ne_zero
  | dia _ ih => exact ih

/-- A variable has zero leaf occurrences in `φ` if and only if it does not occur in `φ`. -/
theorem varCount_eq_zero_iff {φ : ModalBasisFormula F V} {p : V} :
    φ.varCount p = 0 ↔ p ∉ φ.vars := by
  rw [mem_vars_iff_varCount_pos, Nat.pos_iff_ne_zero, not_not]

@[simp] theorem varCount_verum (p : V) (h) : (verum (F := F) h).varCount p = 0 := rfl

@[simp] theorem varCount_falsum (p : V) (h) : (falsum (F := F) h).varCount p = 0 := rfl

@[simp] theorem varCount_neg (p : V) (h) (φ : ModalBasisFormula F V) :
    (neg h φ).varCount p = φ.varCount p := Fin.sum_univ_one _

@[simp] theorem varCount_conj (p : V) (h) (φ ψ : ModalBasisFormula F V) :
    (conj h φ ψ).varCount p = φ.varCount p + ψ.varCount p := Fin.sum_univ_two _

@[simp] theorem varCount_disj (p : V) (h) (φ ψ : ModalBasisFormula F V) :
    (disj h φ ψ).varCount p = φ.varCount p + ψ.varCount p := Fin.sum_univ_two _

@[simp] theorem varCount_biimp (p : V) (h) (φ ψ : ModalBasisFormula F V) :
    (biimp h φ ψ).varCount p = φ.varCount p + ψ.varCount p := Fin.sum_univ_two _

/-- Every unimodal formula has at least one leaf (`1 ≤ φ.leafCount`). -/
theorem one_le_leafCount (φ : ModalBasisFormula F V) : 1 ≤ φ.leafCount := by
  induction φ with
  | var _ => exact le_rfl
  | dia _ ih => exact ih
  | app f _ a ih =>
    simp only [leafCount_app]; split_ifs with hk; · exact le_rfl
    exact (ih ⟨0, Nat.pos_of_ne_zero hk⟩).trans (Finset.single_le_sum
      (f := fun i ↦ (a i).leafCount) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

/-- Sum of $\Diamond$-count and leaf count is bounded above by syntax-tree size. -/
theorem diaCount_add_leafCount_le_size (φ : ModalBasisFormula F V) :
    φ.diaCount + φ.leafCount ≤ φ.size := by
  induction φ with
  | var _ => simp
  | dia _ ih => simp only [diaCount_dia, leafCount_dia, size_dia]; omega
  | app f _ a ih =>
    simp only [diaCount_app, leafCount_app, size_app]; split_ifs with hk
    · simp [Finset.sum_eq_zero fun i : Fin f.arity ↦ fun _ ↦ absurd i.isLt (by omega)]
    · have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ih i
      rw [Finset.sum_add_distrib] at hsum; omega

/-- Leaf count is at most syntax-tree size. -/
theorem leafCount_le_size (φ : ModalBasisFormula F V) : φ.leafCount ≤ φ.size :=
  (Nat.le_add_left _ _).trans (diaCount_add_leafCount_le_size φ)

/-- $\Diamond$-count is at most syntax-tree size. -/
theorem diaCount_le_size (φ : ModalBasisFormula F V) : φ.diaCount ≤ φ.size :=
  (Nat.le_add_right _ _).trans (diaCount_add_leafCount_le_size φ)

/-- Over bases of arity at most $2$, syntax-tree size is bounded by $2^{d(\varphi) + 1} - 1$. -/
theorem size_le_two_pow_depth_succ_sub_one (hF : ∀ f ∈ F, f.arity ≤ 2)
    (φ : ModalBasisFormula F V) : φ.size ≤ 2 ^ (φ.depth + 1) - 1 := by
  induction φ with
  | var _ => simp
  | app f hf a ih =>
    simp only [size_app, depth_app]; split_ifs with hk
    · simp [Finset.sum_eq_zero fun i : Fin f.arity ↦ fun _ ↦ absurd i.isLt (by omega)]
    · set d := Finset.univ.sup (fun i ↦ (a i).depth)
      have hsum : (∑ i : Fin f.arity, (a i).size) ≤ f.arity * (2 ^ (d + 1) - 1) := by
        simpa [Finset.card_univ] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (ih i).trans
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
            (Finset.le_sup (f := fun j ↦ (a j).depth) (Finset.mem_univ i)) 1)) 1)
      have har := Nat.mul_le_mul_right (2 ^ (d + 1) - 1) (hF f hf)
      have hpow := Nat.one_le_pow (d + 1) 2 (by decide)
      rw [Nat.add_comm 1 d, pow_succ']; omega
  | dia ψ ih =>
    have hpow := Nat.one_le_pow (ψ.depth + 1) 2 (by decide)
    simp only [size_dia, depth_dia]; rw [Nat.add_comm 1 ψ.depth, pow_succ']; omega

/-- Canonical embedding $\iota_{\mathrm{PL}}^{\mathrm{ML}}$ of $\Diamond$-free formulas. -/
@[expose] def ofProp : PropBasisFormula F V → ModalBasisFormula F V
  | .var p => .var p
  | .app f hf args => .app f hf (fun i ↦ ofProp (args i))

@[simp, grind =] theorem ofProp_var (p : V) :
    ofProp (.var p : PropBasisFormula F V) = .var p := rfl

@[simp, grind =] theorem ofProp_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → PropBasisFormula F V) :
    ofProp (.app f hf a) = .app f hf (fun i ↦ ofProp (a i)) := rfl

/-- The propositional embedding `ofProp` is injective. -/
theorem ofProp_injective :
    Function.Injective (ofProp : PropBasisFormula F V → ModalBasisFormula F V) := by
  intro ω₁ ω₂ hEq; induction ω₁ generalizing ω₂ with
  | var _ => cases ω₂ <;> simp_all
  | app _ _ _ ih =>
    cases ω₂ with | var _ => simp at hEq | app _ _ _ =>
      simp only [ofProp_app, app.injEq] at hEq; obtain ⟨rfl, ha⟩ := hEq
      simpa [funext_iff] using fun i ↦ ih i (congrFun (eq_of_heq ha) i)

section OfPropMeasures
variable (ω : PropBasisFormula F V)
@[simp] theorem size_ofProp : (ofProp ω).size = ω.size := by induction ω <;> simp_all
@[simp] theorem diaCount_ofProp : (ofProp ω).diaCount = 0 := by induction ω <;> simp_all
@[simp] theorem leafCount_ofProp : (ofProp ω).leafCount = ω.leafCount := by
  induction ω <;> simp_all
@[simp] theorem depth_ofProp : (ofProp ω).depth = ω.depth := by induction ω <;> simp_all
@[simp] theorem vars_ofProp : (ofProp ω).vars = ω.vars := by induction ω <;> simp_all
end OfPropMeasures

@[simp] theorem varCount_ofProp (p : V) (ω : PropBasisFormula F V) :
    (ofProp ω).varCount p = ω.varCount p := by
  induction ω with | var _ => rfl | app _ _ _ ih => simp [ih]

/-- Variable renaming $\mathrm{ren}_r \colon \mathrm{ML}[F](V_1) \to \mathrm{ML}[F](V_2)$. -/
@[expose] def mapVar (r : V₁ → V₂) : ModalBasisFormula F V₁ → ModalBasisFormula F V₂
  | .var p => .var (r p)
  | .app f hf args => .app f hf (fun i ↦ (args i).mapVar r)
  | .dia φ => .dia (φ.mapVar r)

@[simp, grind =] theorem mapVar_var (r : V₁ → V₂) (p : V₁) :
    (var (F := F) p).mapVar r = .var (r p) := rfl

@[simp, grind =] theorem mapVar_app (r : V₁ → V₂) (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V₁) :
    (app f hf a).mapVar r = .app f hf (fun i ↦ (a i).mapVar r) := rfl

@[simp, grind =] theorem mapVar_dia (r : V₁ → V₂) (φ : ModalBasisFormula F V₁) :
    (dia φ).mapVar r = .dia (φ.mapVar r) := rfl

@[simp] theorem mapVar_id (φ : ModalBasisFormula F V) : φ.mapVar id = φ := by
  induction φ <;> simp_all

@[simp] theorem mapVar_comp (r₁ : V₁ → V₂) (r₂ : V₂ → V₃) (φ : ModalBasisFormula F V₁) :
    (φ.mapVar r₁).mapVar r₂ = φ.mapVar (r₂ ∘ r₁) := by
  induction φ <;> simp_all [Function.comp_apply]

/-- Variable renaming commutes with the propositional embedding `ofProp`. -/
theorem mapVar_ofProp (r : V₁ → V₂) (ω : PropBasisFormula F V₁) :
    (ofProp ω).mapVar r = ofProp (ω.mapVar r) := by induction ω <;> simp_all

section MapVarMeasures
variable (r : V₁ → V₂) (φ : ModalBasisFormula F V₁)
@[simp] theorem size_mapVar : (φ.mapVar r).size = φ.size := by induction φ <;> simp_all
@[simp] theorem diaCount_mapVar : (φ.mapVar r).diaCount = φ.diaCount := by
  induction φ <;> simp_all
@[simp] theorem leafCount_mapVar : (φ.mapVar r).leafCount = φ.leafCount := by
  induction φ <;> simp_all
@[simp] theorem depth_mapVar : (φ.mapVar r).depth = φ.depth := by induction φ <;> simp_all
@[simp] theorem vars_mapVar : (φ.mapVar r).vars = r '' φ.vars := by
  induction φ with
  | var _ => simp
  | app _ _ _ ih => simp [ih, Set.image_iUnion]
  | dia _ ih => exact ih
end MapVarMeasures

/-- Simultaneous substitution $\mathrm{sub}_\sigma$ on unimodal formulas. -/
@[expose] def bindVar (σ : V₁ → ModalBasisFormula F V₂) :
    ModalBasisFormula F V₁ → ModalBasisFormula F V₂
  | .var p => σ p
  | .app f hf args => .app f hf (fun i ↦ (args i).bindVar σ)
  | .dia φ => .dia (φ.bindVar σ)

@[simp, grind =] theorem bindVar_var (σ : V₁ → ModalBasisFormula F V₂) (p : V₁) :
    (var (F := F) p).bindVar σ = σ p := rfl

@[simp, grind =] theorem bindVar_app (σ : V₁ → ModalBasisFormula F V₂) (f : BooleanOp)
    (hf : f ∈ F) (a : Fin f.arity → ModalBasisFormula F V₁) :
    (app f hf a).bindVar σ = .app f hf (fun i ↦ (a i).bindVar σ) := rfl

@[simp, grind =] theorem bindVar_dia (σ : V₁ → ModalBasisFormula F V₂)
    (φ : ModalBasisFormula F V₁) : (dia φ).bindVar σ = .dia (φ.bindVar σ) := rfl

@[simp] theorem bindVar_var_left (φ : ModalBasisFormula F V) :
    φ.bindVar ModalBasisFormula.var = φ := by induction φ <;> simp_all

@[simp] theorem bindVar_comp (σ : V₁ → ModalBasisFormula F V₂) (τ : V₂ → ModalBasisFormula F V₃)
    (φ : ModalBasisFormula F V₁) :
    (φ.bindVar σ).bindVar τ = φ.bindVar fun p ↦ (σ p).bindVar τ := by induction φ <;> simp_all

/-- Simultaneous substitution of atomic variables equals variable renaming. -/
theorem bindVar_eq_mapVar (r : V₁ → V₂) (φ : ModalBasisFormula F V₁) :
    φ.bindVar (fun p ↦ .var (r p)) = φ.mapVar r := by induction φ <;> simp_all

/-- Simultaneous substitution depends only on the substitution values on `φ.vars`. -/
theorem bindVar_congr {σ₁ σ₂ : V₁ → ModalBasisFormula F V₂} {φ : ModalBasisFormula F V₁}
    (h : ∀ p ∈ φ.vars, σ₁ p = σ₂ p) : φ.bindVar σ₁ = φ.bindVar σ₂ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | dia _ ih => exact congrArg dia (ih h)
  | app _ _ _ ih =>
    simpa [funext_iff] using fun i ↦ ih i fun p hp ↦ h p (Set.mem_iUnion.mpr ⟨i, hp⟩)

@[simp] theorem vars_bindVar (σ : V₁ → ModalBasisFormula F V₂) (φ : ModalBasisFormula F V₁) :
    (φ.bindVar σ).vars = ⋃ p ∈ φ.vars, (σ p).vars := by
  induction φ with
  | var _ => simp
  | dia _ ih => exact ih
  | app _ _ _ ih =>
    ext q; simp only [bindVar_app, vars_app, Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, p, hp, hq⟩ ↦ ⟨p, ⟨i, hp⟩, hq⟩, fun ⟨p, ⟨i, hp⟩, hq⟩ ↦ ⟨i, p, hp, hq⟩⟩

/-- Simultaneous substitution of propositional formulas commutes with `ofProp`. -/
theorem bindVar_ofProp (σ : V₁ → PropBasisFormula F V₂) (ω : PropBasisFormula F V₁) :
    (ofProp ω).bindVar (fun p ↦ ofProp (σ p)) =
      ofProp (ω.bindVar σ) := by induction ω <;> simp_all

/-- Variable-leaf occurrence count after simultaneous substitution `φ.bindVar σ`. -/
theorem varCount_bindVar (σ : V₁ → ModalBasisFormula F V₂) (φ : ModalBasisFormula F V₁) (q : V₂) :
    (φ.bindVar σ).varCount q = ∑ p ∈ φ.finite_vars.toFinset, φ.varCount p * (σ p).varCount q := by
  suffices h : ∀ S : Finset V₁, (∀ p ∈ φ.vars, p ∈ S) →
      (φ.bindVar σ).varCount q = ∑ p ∈ S, φ.varCount p * (σ p).varCount q from
    h _ fun _ hp ↦ φ.finite_vars.mem_toFinset.mpr hp
  intro S hS; induction φ with
  | var r =>
    rw [bindVar_var, Finset.sum_eq_single r (fun _ _ h ↦ by simp [Ne.symm h])
      (absurd (hS r (Set.mem_singleton r)) ·)]; simp
  | app _ _ _ ih =>
    simp only [bindVar_app, varCount_app]
    simp_rw [fun i ↦ ih i fun p hp ↦ hS p (Set.mem_iUnion.mpr ⟨i, hp⟩)]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  | dia _ ih => exact ih hS

/-- Exact syntax-tree size identity for simultaneous substitution `φ.bindVar σ`. -/
theorem size_bindVar_eq (σ : V₁ → ModalBasisFormula F V₂) (φ : ModalBasisFormula F V₁) :
    (φ.bindVar σ).size + ∑ p ∈ φ.finite_vars.toFinset, φ.varCount p =
      φ.size + ∑ p ∈ φ.finite_vars.toFinset, φ.varCount p * (σ p).size := by
  suffices h : ∀ S : Finset V₁, (∀ p ∈ φ.vars, p ∈ S) →
      (φ.bindVar σ).size + ∑ p ∈ S, φ.varCount p = φ.size + ∑ p ∈ S, φ.varCount p * (σ p).size
    from h _ fun _ hp ↦ φ.finite_vars.mem_toFinset.mpr hp
  intro S hS; induction φ with
  | var r =>
    have hr := hS r (Set.mem_singleton r)
    rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [Ne.symm h]) (absurd hr ·),
      Finset.sum_eq_single r (fun _ _ h ↦ by simp [Ne.symm h]) (absurd hr ·)]; simp [Nat.add_comm]
  | app _ _ _ ih =>
    simp only [bindVar_app, size_app, varCount_app, Finset.sum_mul]
    rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S), Nat.add_assoc, Nat.add_assoc,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦
      ih i fun p hp ↦ hS p (Set.mem_iUnion.mpr ⟨i, hp⟩))
  | dia _ ih => simp only [bindVar_dia, size_dia, varCount_dia]; have hih := ih hS; omega

/-- Multiplicative upper bound on `(φ.bindVar σ).size` when substituted sizes are at most `c`. -/
theorem size_bindVar_le {σ : V₁ → ModalBasisFormula F V₂} {φ : ModalBasisFormula F V₁} {c : ℕ}
    (hc : 1 ≤ c) (hσ : ∀ q ∈ φ.vars, (σ q).size ≤ c) : (φ.bindVar σ).size ≤ φ.size * c := by
  induction φ with
  | var q => simpa using hσ q (Set.mem_singleton q)
  | app _ _ _ ih =>
    simp only [bindVar_app, size_app, Nat.add_mul, Nat.one_mul, Finset.sum_mul]
    exact Nat.add_le_add hc
      (Finset.sum_le_sum fun i _ ↦ ih i fun q hq ↦ hσ q (Set.mem_iUnion.mpr ⟨i, hq⟩))
  | dia _ ih =>
    simp only [bindVar_dia, size_dia, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hc (ih hσ)

/-- Single-variable substitution replacing $x \in V$ by $\beta$ and fixing all other variables. -/
@[expose] noncomputable def substSingle (φ : ModalBasisFormula F V) (x : V)
    (β : ModalBasisFormula F V) : ModalBasisFormula F V :=
  φ.bindVar fun q ↦ by classical exact if q = x then β else .var q

@[simp, grind =] theorem substSingle_var_self (x : V) (β : ModalBasisFormula F V) :
    (var (F := F) x).substSingle x β = β := by classical simp [substSingle]

@[simp] theorem substSingle_var_of_ne {q x : V} (h : q ≠ x) (β : ModalBasisFormula F V) :
    (var (F := F) q).substSingle x β = .var q := by classical simp [substSingle, h]

@[simp, grind =] theorem substSingle_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) (x : V) (β : ModalBasisFormula F V) :
    (app f hf a).substSingle x β = .app f hf (fun i ↦ (a i).substSingle x β) := rfl

@[simp, grind =] theorem substSingle_dia (φ : ModalBasisFormula F V) (x : V)
    (β : ModalBasisFormula F V) : (dia φ).substSingle x β = .dia (φ.substSingle x β) := rfl

@[simp] theorem substSingle_of_notMem_vars {φ : ModalBasisFormula F V} {x : V}
    (hx : x ∉ φ.vars) (β : ModalBasisFormula F V) : φ.substSingle x β = φ :=
  (bindVar_congr fun _ hq ↦ by
    classical split_ifs with hEq
    · exact absurd (hEq ▸ hq) hx
    · rfl).trans (bindVar_var_left φ)

/-- Exact syntax-tree size equation for read-once single-variable substitution. -/
theorem size_substSingle_eq {φ : ModalBasisFormula F V} {x : V} (hx : φ.varCount x = 1)
    (β : ModalBasisFormula F V) : (φ.substSingle x β).size + 1 = φ.size + β.size := by
  suffices h : ∀ ψ : ModalBasisFormula F V,
      (ψ.substSingle x β).size + ψ.varCount x = ψ.size + ψ.varCount x * β.size by
    simpa [hx] using h φ
  intro ψ; induction ψ with
  | var q => by_cases h : q = x <;> [subst h; skip] <;> simp [*, Nat.add_comm]
  | app _ _ _ ih =>
    simp only [substSingle_app, size_app, varCount_app, Finset.sum_mul]
    rw [Nat.add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ ih i,
      Finset.sum_add_distrib, ← Nat.add_assoc]
  | dia _ ih => simp only [substSingle_dia, size_dia, varCount_dia]; omega

/-- Exact leaf-count equation for read-once single-variable substitution. -/
theorem leafCount_substSingle_eq {φ : ModalBasisFormula F V} {x : V} (hx : φ.varCount x = 1)
    (β : ModalBasisFormula F V) :
    (φ.substSingle x β).leafCount + 1 = φ.leafCount + β.leafCount := by
  suffices h : ∀ ψ : ModalBasisFormula F V,
      (ψ.substSingle x β).leafCount + ψ.varCount x = ψ.leafCount + ψ.varCount x * β.leafCount by
    simpa [hx] using h φ
  intro ψ; induction ψ with
  | var q => by_cases h : q = x <;> [subst h; skip] <;> simp [*, Nat.add_comm]
  | app f _ _ ih =>
    simp only [substSingle_app, leafCount_app, varCount_app, Finset.sum_mul]; split_ifs with hk
    · simp [Finset.sum_eq_zero fun i : Fin f.arity ↦ fun _ ↦ absurd i.isLt (by omega)]
    · rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ ih i, Finset.sum_add_distrib]
  | dia _ ih => exact ih

/-- $\Diamond$-count formula for single-variable substitution. -/
theorem diaCount_substSingle (φ : ModalBasisFormula F V) (x : V) (β : ModalBasisFormula F V) :
    (φ.substSingle x β).diaCount = φ.diaCount + φ.varCount x * β.diaCount := by
  induction φ with
  | var q => by_cases h : q = x <;> [subst h; skip] <;> simp [*]
  | app _ _ _ ih =>
    simp only [substSingle_app, diaCount_app, varCount_app, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ ih i
  | dia _ ih => simp only [substSingle_dia, diaCount_dia, varCount_dia, ih, Nat.add_assoc]

/-- Propositional template substitution $\omega(\beta_1, \dots, \beta_k)$ in $\mathrm{ML}[G](V)$. -/
@[expose] noncomputable def substTemplate {k : ℕ} (ω : PropBasisFormula G V) (p : Fin k → V)
    (β : Fin k → ModalBasisFormula G V) : ModalBasisFormula G V :=
  (ofProp ω).bindVar fun q ↦
    by classical exact if h : ∃ j : Fin k, p j = q then β h.choose else .var q

@[simp] theorem substTemplate_var_apply {k : ℕ} {p : Fin k → V} (hp : Function.Injective p)
    (β : Fin k → ModalBasisFormula G V) (i : Fin k) : substTemplate (.var (p i)) p β = β i := by
  classical simp only [substTemplate, ofProp_var, bindVar_var]; split_ifs with hex
  · exact congrArg β (hp hex.choose_spec)
  · exact absurd ⟨i, rfl⟩ hex

@[simp] theorem substTemplate_var_of_notMem_range {k : ℕ} {p : Fin k → V}
    (β : Fin k → ModalBasisFormula G V) {q : V} (hq : q ∉ Set.range p) :
    substTemplate (.var q) p β = .var q := by
  classical have hno : ¬ ∃ j : Fin k, p j = q := hq; simp [substTemplate, hno]

@[simp, grind =] theorem substTemplate_app {k : ℕ} (f : BooleanOp) (hf : f ∈ G)
    (a : Fin f.arity → PropBasisFormula G V) (p : Fin k → V) (β : Fin k → ModalBasisFormula G V) :
    substTemplate (.app f hf a) p β = .app f hf (fun i ↦ substTemplate (a i) p β) := rfl

@[simp] theorem substTemplate_opTuple {f : BooleanOp} (hf : f ∈ G) {p : Fin f.arity → V}
    (hp : Function.Injective p) (β : Fin f.arity → ModalBasisFormula G V) :
    substTemplate (PropBasisFormula.opTuple f hf p) p β = .app f hf β := by
  simp [PropBasisFormula.opTuple_def, hp]

/-- Read-once template substitution size bound when $|\omega|_{p_i} \le 1$. -/
theorem size_substTemplate_le {k : ℕ} (ω : PropBasisFormula G V) (p : Fin k → V)
    (β : Fin k → ModalBasisFormula G V) {i : Fin k} (hi : ω.varCount (p i) ≤ 1) :
    (substTemplate ω p β).size ≤
      (β i).size + ω.size * (1 + ∑ j ∈ Finset.univ.erase i, (β j).size) := by
  set M := 1 + ∑ j ∈ Finset.univ.erase i, (β j).size
  suffices hgen : ∀ θ : PropBasisFormula G V,
      (substTemplate θ p β).size ≤ θ.varCount (p i) * (β i).size + θ.size * M from
    (hgen ω).trans (Nat.add_le_add_right (by simpa using Nat.mul_le_mul_right (β i).size hi) _)
  intro θ; induction θ with
  | var q =>
    classical
    simp only [substTemplate, ofProp_var, bindVar_var, PropBasisFormula.size_var, Nat.one_mul]
    split_ifs with hex
    · by_cases hji : hex.choose = i
      · have hq : q = p i := hex.choose_spec.symm.trans (congrArg p hji); subst hq
        rw [hji, PropBasisFormula.varCount_var_self, Nat.one_mul]; exact Nat.le_add_right _ _
      · exact ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr
          ⟨hji, Finset.mem_univ _⟩)).trans (Nat.le_add_left _ 1)).trans (Nat.le_add_left M _)
    · simp only [size_var]; omega
  | app _ _ _ ih =>
    simp only [substTemplate_app, size_app, PropBasisFormula.varCount_app,
      PropBasisFormula.size_app]
    have hsum := Nat.add_le_add_left (Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ ih s) 1
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- $\Diamond$-count formula for template substitution along an injective variable tuple `p`. -/
theorem diaCount_substTemplate {k : ℕ} (ω : PropBasisFormula G V) {p : Fin k → V}
    (hp : Function.Injective p) (β : Fin k → ModalBasisFormula G V) :
    (substTemplate ω p β).diaCount = ∑ j : Fin k, ω.varCount (p j) * (β j).diaCount := by
  induction ω with
  | var q =>
    by_cases hq : q ∈ Set.range p
    · obtain ⟨j₀, rfl⟩ := hq
      rw [substTemplate_var_apply hp, Finset.sum_eq_single j₀
        (fun _ _ hj ↦ by rw [PropBasisFormula.varCount_var_of_ne (hp.ne hj.symm), zero_mul])
        (absurd (Finset.mem_univ j₀) ·), PropBasisFormula.varCount_var_self, one_mul]
    · rw [substTemplate_var_of_notMem_range β hq, diaCount_var, eq_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [PropBasisFormula.varCount_var_of_ne (fun hEq ↦ hq ⟨j, hEq.symm⟩), zero_mul]
  | app _ _ _ ih =>
    simp only [substTemplate_app, diaCount_app, PropBasisFormula.varCount_app, ih]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Basis inclusion $\iota_{F_1 \subseteq F_2}$ on unimodal formulas. -/
@[expose] def castLE (h : F₁ ⊆ F₂) : ModalBasisFormula F₁ V → ModalBasisFormula F₂ V
  | .var p => .var p
  | .app f hf args => .app f (h hf) (fun i ↦ (args i).castLE h)
  | .dia φ => .dia (φ.castLE h)

@[simp, grind =] theorem castLE_var (h : F₁ ⊆ F₂) (p : V) :
    (var p : ModalBasisFormula F₁ V).castLE h = .var p := rfl

@[simp, grind =] theorem castLE_app (h : F₁ ⊆ F₂) (f : BooleanOp) (hf : f ∈ F₁)
    (a : Fin f.arity → ModalBasisFormula F₁ V) :
    (app f hf a).castLE h = .app f (h hf) (fun i ↦ (a i).castLE h) := rfl

@[simp, grind =] theorem castLE_dia (h : F₁ ⊆ F₂) (φ : ModalBasisFormula F₁ V) :
    (dia φ).castLE h = .dia (φ.castLE h) := rfl

@[simp] theorem castLE_rfl (φ : ModalBasisFormula F V) : φ.castLE Set.Subset.rfl = φ := by
  induction φ <;> simp_all

@[simp] theorem castLE_castLE (h₁₂ : F₁ ⊆ F₂) (h₂₃ : F₂ ⊆ F₃) (φ : ModalBasisFormula F₁ V) :
    (φ.castLE h₁₂).castLE h₂₃ = φ.castLE (h₁₂.trans h₂₃) := by induction φ <;> simp_all

/-- Basis inclusion `castLE` is injective. -/
theorem castLE_injective (h : F₁ ⊆ F₂) : Function.Injective (castLE (V := V) h) := by
  intro φ ψ hEq; induction φ generalizing ψ with
  | var _ => cases ψ <;> simp_all
  | app _ _ _ ih =>
    cases ψ with | var _ => simp at hEq | dia _ => simp at hEq | app _ _ _ =>
      simp only [castLE_app, app.injEq] at hEq; obtain ⟨rfl, ha⟩ := hEq
      simpa [funext_iff] using fun i ↦ ih i (congrFun (eq_of_heq ha) i)
  | dia _ ih =>
    cases ψ <;> simp only [castLE_dia, castLE_var, castLE_app, reduceCtorEq, dia.injEq] at hEq
    exact congrArg dia (ih hEq)

section CastLEMeasures
variable (h : F₁ ⊆ F₂) (φ : ModalBasisFormula F₁ V)
@[simp] theorem size_castLE : (φ.castLE h).size = φ.size := by induction φ <;> simp_all
@[simp] theorem diaCount_castLE : (φ.castLE h).diaCount = φ.diaCount := by
  induction φ <;> simp_all
@[simp] theorem leafCount_castLE : (φ.castLE h).leafCount = φ.leafCount := by
  induction φ <;> simp_all
@[simp] theorem depth_castLE : (φ.castLE h).depth = φ.depth := by induction φ <;> simp_all
@[simp] theorem vars_castLE : (φ.castLE h).vars = φ.vars := by induction φ <;> simp_all
end CastLEMeasures

@[simp] theorem varCount_castLE (h : F₁ ⊆ F₂) (p : V) (φ : ModalBasisFormula F₁ V) :
    (φ.castLE h).varCount p = φ.varCount p := by
  induction φ with | var _ => rfl | app _ _ _ ih => simp [ih] | dia _ ih => exact ih

/-- Basis inclusion commutes with the propositional embedding `ofProp`. -/
theorem ofProp_castLE (h : F₁ ⊆ F₂) (ω : PropBasisFormula F₁ V) :
    (ofProp ω).castLE h = ofProp (ω.castLE h) := by induction ω <;> simp_all

/-- Basis inclusion commutes with variable renaming `mapVar`. -/
theorem mapVar_castLE (h : F₁ ⊆ F₂) (r : V₁ → V₂) (φ : ModalBasisFormula F₁ V₁) :
    (φ.castLE h).mapVar r = (φ.mapVar r).castLE h := by induction φ <;> simp_all

/-- Basis inclusion commutes with simultaneous substitution `bindVar`. -/
theorem bindVar_castLE (h : F₁ ⊆ F₂) (σ : V₁ → ModalBasisFormula F₁ V₂)
    (φ : ModalBasisFormula F₁ V₁) :
    (φ.castLE h).bindVar (fun p ↦ (σ p).castLE h) = (φ.bindVar σ).castLE h := by
  induction φ <;> simp_all

/-- Recursive translation from $\mathrm{ML}[\mathrm{DMor}](V)$ to classical `ModalFormula V`. -/
@[expose] def toModalFormula : ModalBasisFormula BooleanOp.deMorganBasis V → ModalFormula V
  | .var p => .var p
  | .dia φ => .dia φ.toModalFormula
  | .app f _ a =>
      if h : f = BooleanOp.neg then .neg (a ⟨0, by rw [h]; decide⟩).toModalFormula
      else if h : f = BooleanOp.conj then
        .and (a ⟨0, by rw [h]; decide⟩).toModalFormula (a ⟨1, by rw [h]; decide⟩).toModalFormula
      else if h : f = BooleanOp.disj then
        .or (a ⟨0, by rw [h]; decide⟩).toModalFormula (a ⟨1, by rw [h]; decide⟩).toModalFormula
      else if f = BooleanOp.verum then .top else .bot

@[simp] theorem toModalFormula_var (p : V) :
    (var p : ModalBasisFormula BooleanOp.deMorganBasis V).toModalFormula = .var p := rfl

@[simp] theorem toModalFormula_dia (φ : ModalBasisFormula BooleanOp.deMorganBasis V) :
    (dia φ).toModalFormula = .dia φ.toModalFormula := rfl

@[simp] theorem toModalFormula_neg (h) (φ : ModalBasisFormula BooleanOp.deMorganBasis V) :
    (neg h φ).toModalFormula = .neg φ.toModalFormula := by simp [neg, toModalFormula]

@[simp] theorem toModalFormula_conj (h) (φ ψ : ModalBasisFormula BooleanOp.deMorganBasis V) :
    (conj h φ ψ).toModalFormula = .and φ.toModalFormula ψ.toModalFormula := by
  simp [conj, toModalFormula, show BooleanOp.conj ≠ BooleanOp.neg by decide]

@[simp] theorem toModalFormula_disj (h) (φ ψ : ModalBasisFormula BooleanOp.deMorganBasis V) :
    (disj h φ ψ).toModalFormula = .or φ.toModalFormula ψ.toModalFormula := by
  dsimp [disj, toModalFormula]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)

@[simp] theorem toModalFormula_verum (h) :
    (verum h : ModalBasisFormula BooleanOp.deMorganBasis V).toModalFormula = .top := by
  dsimp [verum, toModalFormula]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)

@[simp] theorem toModalFormula_falsum (h) :
    (falsum h : ModalBasisFormula BooleanOp.deMorganBasis V).toModalFormula = .bot := by
  dsimp [falsum, toModalFormula]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)

/-- Recursive translation from classical `ModalFormula V` to $\mathrm{ML}[\mathrm{DMor}](V)$,
interpreting $\Box\varphi$ as $\lnot\Diamond\lnot\varphi$. -/
@[expose] def ofModalFormula : ModalFormula V → ModalBasisFormula BooleanOp.deMorganBasis V
  | .var p => .var p
  | .top => verum BooleanOp.verum_mem_deMorganBasis
  | .bot => falsum BooleanOp.falsum_mem_deMorganBasis
  | .and φ ψ => conj BooleanOp.conj_mem_deMorganBasis (ofModalFormula φ) (ofModalFormula ψ)
  | .or φ ψ => disj BooleanOp.disj_mem_deMorganBasis (ofModalFormula φ) (ofModalFormula ψ)
  | .neg φ => neg BooleanOp.neg_mem_deMorganBasis (ofModalFormula φ)
  | .box φ => neg BooleanOp.neg_mem_deMorganBasis
      (.dia (neg BooleanOp.neg_mem_deMorganBasis (ofModalFormula φ)))
  | .dia φ => .dia (ofModalFormula φ)

end ModalBasisFormula
end Syntax

/-- Pointed Kripke structure $S = (W, R, V, \iota)$ with worlds in `Type w` and variables in
`Type u`. -/
structure PointedKripke.{w, u} (V : Type u) : Type (max (w + 1) u) where
  /-- Carrier type $W$ of possible worlds. -/
  World : Type w
  /-- Binary accessibility relation $R \subseteq W \times W$. -/
  rel : SetRel World World
  /-- Atomic valuation $V \colon \mathcal{V} \to \mathcal{P}(W)$. -/
  val : V → Set World
  /-- Distinguished initial world $\iota \in W$. -/
  init : World

namespace PointedKripke
universe w w₁ w₂ u u₁ u₂

/-- Default one-world pointed Kripke structure with empty accessibility and valuation. -/
instance instInhabited.{v, z} (V : Type z) : Inhabited (PointedKripke.{v, z} V) :=
  ⟨⟨PUnit.{v + 1}, ∅, fun _ ↦ ∅, PUnit.unit⟩⟩

/-- `PointedKripke.{v, z} V` is nontrivial (empty vs universal accessibility on `PUnit`). -/
instance instNontrivial.{v, z} (V : Type z) : Nontrivial (PointedKripke.{v, z} V) :=
  ⟨⟨⟨PUnit.{v + 1}, ∅, fun _ ↦ ∅, PUnit.unit⟩, ⟨PUnit.{v + 1}, Set.univ, fun _ ↦ ∅, PUnit.unit⟩,
    fun h ↦ Set.notMem_empty _
      ((congrArg (fun S ↦ (S.init, S.init) ∈ S.rel) h).mpr (Set.mem_univ _))⟩⟩

variable {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {F F₁ F₂ F₃ G : Set BooleanOp}

/-- Re-pointed Kripke structure replacing `S.init` by `w : S.World`. -/
@[expose] def withInit (S : PointedKripke.{w, u} V) (w : S.World) : PointedKripke.{w, u} V :=
  ⟨S.World, S.rel, S.val, w⟩

section WithInitSimp
variable (S : PointedKripke.{w, u} V) (w : S.World)
@[simp] theorem withInit_world : (S.withInit w).World = S.World := rfl
@[simp] theorem withInit_rel : (S.withInit w).rel = S.rel := rfl
@[simp] theorem withInit_val : (S.withInit w).val = S.val := rfl
@[simp] theorem withInit_init : (S.withInit w).init = w := rfl
end WithInitSimp

@[simp] theorem withInit_self (S : PointedKripke.{w, u} V) : S.withInit S.init = S := rfl

/-- Pointed Kripke structure keeping `(S.World, S.rel, S.init)` with a new valuation `val'`. -/
@[expose] def withVal (S : PointedKripke.{w, u₁} V₁) (val' : V₂ → Set S.World) :
    PointedKripke.{w, u₂} V₂ := ⟨S.World, S.rel, val', S.init⟩

/-- World-level Kripke satisfaction $(S, w) \models \varphi$ for $\varphi$ in
$\mathrm{ML}[F](V)$. -/
@[expose] def SatisfiesAt (S : PointedKripke.{w, u} V) (w : S.World) :
    ModalBasisFormula F V → Prop
  | .var p => w ∈ S.val p
  | .app f _ args => f (fun i ↦ by classical exact decide (SatisfiesAt S w (args i))) = true
  | .dia φ => ∃ v : S.World, (w, v) ∈ S.rel ∧ SatisfiesAt S v φ
termination_by structural φ => φ

/-- Pointed satisfaction $S \models \varphi$, defined as $(S, \iota) \models \varphi$. -/
@[expose] def Models (S : PointedKripke.{w, u} V) (φ : ModalBasisFormula F V) : Prop :=
  S.SatisfiesAt S.init φ

/-- Pointed satisfaction `S.Models φ` unfolds to world satisfaction at `S.init`. -/
lemma models_iff {S : PointedKripke.{w, u} V} {φ : ModalBasisFormula F V} :
    S.Models φ ↔ S.SatisfiesAt S.init φ := Iff.rfl

private lemma boolOp_decide_iff {f : BooleanOp} {P Q : Fin f.arity → Prop} (h : ∀ i, P i ↔ Q i) :
    (f (fun i ↦ by classical exact decide (P i)) = true) ↔
      (f (fun i ↦ by classical exact decide (Q i)) = true) := by
  classical exact iff_of_eq (congrArg (f · = true) (funext fun i ↦ decide_eq_decide.mpr (h i)))

section EvalSimp
open ModalBasisFormula
variable (S : PointedKripke.{w, u} V)

@[simp, grind =] theorem satisfiesAt_var (w : S.World) (p : V) :
    S.SatisfiesAt w (.var p : ModalBasisFormula F V) ↔ w ∈ S.val p := Iff.rfl

@[simp, grind =] theorem models_var (p : V) :
    S.Models (.var p : ModalBasisFormula F V) ↔ S.init ∈ S.val p := Iff.rfl

@[simp, grind =] theorem satisfiesAt_app (w : S.World) (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) : S.SatisfiesAt w (.app f hf a) ↔
      f (fun i ↦ by classical exact decide (S.SatisfiesAt w (a i))) = true := Iff.rfl

@[simp, grind =] theorem models_app (f : BooleanOp) (hf : f ∈ F)
    (a : Fin f.arity → ModalBasisFormula F V) : S.Models (.app f hf a) ↔
      f (fun i ↦ by classical exact decide (S.Models (a i))) = true := Iff.rfl

@[simp, grind =] theorem satisfiesAt_dia (w : S.World) (φ : ModalBasisFormula F V) :
    S.SatisfiesAt w (.dia φ) ↔ ∃ v : S.World, (w, v) ∈ S.rel ∧ S.SatisfiesAt v φ := Iff.rfl

@[simp, grind =] theorem models_dia (φ : ModalBasisFormula F V) :
    S.Models (.dia φ) ↔ ∃ v : S.World, (S.init, v) ∈ S.rel ∧ S.SatisfiesAt v φ := Iff.rfl

@[simp] theorem satisfiesAt_withInit (u₀ w : S.World) (φ : ModalBasisFormula F V) :
    (S.withInit u₀).SatisfiesAt w φ ↔ S.SatisfiesAt w φ := by
  cases S; dsimp only [withInit] at w ⊢; induction φ generalizing w with
  | var _ => rfl | app _ _ _ ih => exact boolOp_decide_iff fun i ↦ ih i w
  | dia _ ih => exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

@[simp] theorem models_withInit (w : S.World) (φ : ModalBasisFormula F V) :
    (S.withInit w).Models φ ↔ S.SatisfiesAt w φ := satisfiesAt_withInit S w w φ

@[simp] theorem satisfiesAt_verum (w : S.World) (h : BooleanOp.verum ∈ F) :
    S.SatisfiesAt w (verum (F := F) h) ↔ True := iff_true_intro rfl

@[simp] theorem models_verum (h : BooleanOp.verum ∈ F) :
    S.Models (verum (F := F) h) ↔ True := iff_true_intro rfl

@[simp] theorem satisfiesAt_falsum (w : S.World) (h) : ¬ S.SatisfiesAt w (falsum (F := F) h) := by
  change ¬ (BooleanOp.falsum _ = true); simp

@[simp] theorem models_falsum (h) :
    ¬ S.Models (falsum (F := F) h) := satisfiesAt_falsum S S.init h

@[simp] theorem satisfiesAt_neg (w : S.World) (h) (φ : ModalBasisFormula F V) :
    S.SatisfiesAt w (neg h φ) ↔ ¬ S.SatisfiesAt w φ := by
  change (BooleanOp.neg _ = true) ↔ _; classical simp

@[simp] theorem models_neg (h) (φ : ModalBasisFormula F V) :
    S.Models (neg h φ) ↔ ¬ S.Models φ := satisfiesAt_neg S S.init h φ

@[simp] theorem satisfiesAt_conj (w : S.World) (h) (φ ψ : ModalBasisFormula F V) :
    S.SatisfiesAt w (conj h φ ψ) ↔ S.SatisfiesAt w φ ∧ S.SatisfiesAt w ψ := by
  change (BooleanOp.conj _ = true) ↔ _; classical simp

@[simp] theorem models_conj (h) (φ ψ : ModalBasisFormula F V) :
    S.Models (conj h φ ψ) ↔ S.Models φ ∧ S.Models ψ := satisfiesAt_conj S S.init h φ ψ

@[simp] theorem satisfiesAt_disj (w : S.World) (h) (φ ψ : ModalBasisFormula F V) :
    S.SatisfiesAt w (disj h φ ψ) ↔ S.SatisfiesAt w φ ∨ S.SatisfiesAt w ψ := by
  change (BooleanOp.disj _ = true) ↔ _; classical simp

@[simp] theorem models_disj (h) (φ ψ : ModalBasisFormula F V) :
    S.Models (disj h φ ψ) ↔ S.Models φ ∨ S.Models ψ := satisfiesAt_disj S S.init h φ ψ

@[simp] theorem satisfiesAt_biimp (w : S.World) (h) (φ ψ : ModalBasisFormula F V) :
    S.SatisfiesAt w (biimp h φ ψ) ↔ (S.SatisfiesAt w φ ↔ S.SatisfiesAt w ψ) := by
  change (BooleanOp.biimp _ = true) ↔ _; classical simp

@[simp] theorem models_biimp (h) (φ ψ : ModalBasisFormula F V) :
    S.Models (biimp h φ ψ) ↔ (S.Models φ ↔ S.Models ψ) := satisfiesAt_biimp S S.init h φ ψ

@[simp] theorem satisfiesAt_disjList (w : S.World) (hv : BooleanOp.falsum ∈ F)
    (hd : BooleanOp.disj ∈ F) (l : List (ModalBasisFormula F V)) :
    S.SatisfiesAt w (disjList hv hd l) ↔ ∃ φ ∈ l, S.SatisfiesAt w φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp] theorem models_disjList (hv : BooleanOp.falsum ∈ F) (hd : BooleanOp.disj ∈ F)
    (l : List (ModalBasisFormula F V)) :
    S.Models (disjList hv hd l) ↔ ∃ φ ∈ l, S.Models φ := satisfiesAt_disjList S S.init hv hd l

@[simp] theorem satisfiesAt_castLE (w : S.World) (h : F₁ ⊆ F₂) (φ : ModalBasisFormula F₁ V) :
    S.SatisfiesAt w (φ.castLE h) ↔ S.SatisfiesAt w φ := by
  induction φ generalizing w with
  | var _ => rfl | app _ _ _ ih => exact boolOp_decide_iff fun i ↦ ih i w
  | dia _ ih => exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

@[simp] theorem models_castLE (h : F₁ ⊆ F₂) (φ : ModalBasisFormula F₁ V) :
    S.Models (φ.castLE h) ↔ S.Models φ := satisfiesAt_castLE S S.init h φ

@[simp] theorem satisfiesAt_ofProp (w : S.World) (ω : PropBasisFormula F V) :
    S.SatisfiesAt w (ofProp ω) ↔
      ω.eval (fun p ↦ by classical exact decide (w ∈ S.val p)) = true := by
  induction ω with
  | var _ => classical simp
  | app f _ a ih =>
    simp only [ofProp_app, satisfiesAt_app, PropBasisFormula.eval_app]
    refine iff_of_eq (congrArg (f · = true) (funext fun i ↦ ?_))
    classical cases hb : (a i).eval (fun p ↦ decide (w ∈ S.val p)) <;> simp [ih i, hb]

@[simp] theorem models_ofProp (ω : PropBasisFormula F V) :
    S.Models (ofProp ω) ↔ ω.eval (fun p ↦ by classical exact decide (S.init ∈ S.val p)) = true :=
  satisfiesAt_ofProp S S.init ω

end EvalSimp

/-- World satisfaction depends only on the atomic valuation on variables occurring in `φ`. -/
theorem satisfiesAt_withVal_congr (S : PointedKripke.{w, u₁} V₁) {val₁ val₂ : V₂ → Set S.World}
    {φ : ModalBasisFormula F V₂} (h : ∀ p ∈ φ.vars, val₁ p = val₂ p) (w : S.World) :
    (S.withVal val₁).SatisfiesAt w φ ↔ (S.withVal val₂).SatisfiesAt w φ := by
  cases S; dsimp only [withVal] at w ⊢; induction φ generalizing w with
  | var p => simp [h p (Set.mem_singleton p)]
  | app _ _ _ ih =>
    exact boolOp_decide_iff fun i ↦ ih i (fun p hp ↦ h p (Set.mem_iUnion.mpr ⟨i, hp⟩)) w
  | dia _ ih => exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih h v

@[simp] theorem satisfiesAt_bindVar (S : PointedKripke.{w, u₂} V₂) (w : S.World)
    (σ : V₁ → ModalBasisFormula F V₂) (φ : ModalBasisFormula F V₁) :
    S.SatisfiesAt w (φ.bindVar σ) ↔
      (S.withVal fun p ↦ {v | S.SatisfiesAt v (σ p)}).SatisfiesAt w φ := by
  cases S; dsimp only [withVal] at w ⊢; induction φ generalizing w with
  | var _ => rfl | app _ _ _ ih => exact boolOp_decide_iff fun i ↦ ih i w
  | dia _ ih => exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

@[simp] theorem models_bindVar (S : PointedKripke.{w, u₂} V₂) (σ : V₁ → ModalBasisFormula F V₂)
    (φ : ModalBasisFormula F V₁) :
    S.Models (φ.bindVar σ) ↔ (S.withVal fun p ↦ {v | S.SatisfiesAt v (σ p)}).Models φ :=
  satisfiesAt_bindVar S S.init σ φ

@[simp] theorem satisfiesAt_mapVar (S : PointedKripke.{w, u₂} V₂) (w : S.World) (r : V₁ → V₂)
    (φ : ModalBasisFormula F V₁) :
    S.SatisfiesAt w (φ.mapVar r) ↔ (S.withVal (S.val ∘ r)).SatisfiesAt w φ := by
  rw [← ModalBasisFormula.bindVar_eq_mapVar, satisfiesAt_bindVar]; rfl

@[simp] theorem models_mapVar (S : PointedKripke.{w, u₂} V₂) (r : V₁ → V₂)
    (φ : ModalBasisFormula F V₁) : S.Models (φ.mapVar r) ↔ (S.withVal (S.val ∘ r)).Models φ :=
  satisfiesAt_mapVar S S.init r φ

@[simp] theorem satisfiesAt_substSingle (S : PointedKripke.{w, u} V) (w : S.World)
    (φ : ModalBasisFormula F V) (x : V) (β : ModalBasisFormula F V) :
    S.SatisfiesAt w (φ.substSingle x β) ↔ (S.withVal fun q ↦
      by classical exact if q = x then {v | S.SatisfiesAt v β} else S.val q).SatisfiesAt w φ := by
  rw [ModalBasisFormula.substSingle, satisfiesAt_bindVar]
  exact satisfiesAt_withVal_congr S (fun q _ ↦ by classical ext; split_ifs <;> rfl) w

@[simp] theorem models_substSingle (S : PointedKripke.{w, u} V) (φ : ModalBasisFormula F V)
    (x : V) (β : ModalBasisFormula F V) : S.Models (φ.substSingle x β) ↔ (S.withVal fun q ↦
      by classical exact if q = x then {v | S.SatisfiesAt v β} else S.val q).Models φ :=
  satisfiesAt_substSingle S S.init φ x β

@[simp] theorem satisfiesAt_substTemplate (S : PointedKripke.{w, u} V) (w : S.World) {k : ℕ}
    (ω : PropBasisFormula G V) (p : Fin k → V) (β : Fin k → ModalBasisFormula G V) :
    S.SatisfiesAt w (ModalBasisFormula.substTemplate ω p β) ↔ ω.eval (fun q ↦ @decide
      (S.SatisfiesAt w (@dite _ (∃ j, p j = q) (Classical.propDecidable _)
        (fun h ↦ β h.choose) (fun _ ↦ .var q))) (Classical.propDecidable _)) = true := by
  cases S; rw [ModalBasisFormula.substTemplate, satisfiesAt_bindVar]; dsimp [withVal]
  rw [satisfiesAt_ofProp]; exact iff_of_eq (congrArg (ω.eval · = true) (funext fun q ↦ by
    classical exact decide_eq_decide.mpr (by dsimp; split_ifs <;> rfl)))

@[simp] theorem models_substTemplate (S : PointedKripke.{w, u} V) {k : ℕ}
    (ω : PropBasisFormula G V) (p : Fin k → V) (β : Fin k → ModalBasisFormula G V) :
    S.Models (ModalBasisFormula.substTemplate ω p β) ↔ ω.eval (fun q ↦ @decide
      (S.Models (@dite _ (∃ j, p j = q) (Classical.propDecidable _)
        (fun h ↦ β h.choose) (fun _ ↦ .var q))) (Classical.propDecidable _)) = true :=
  satisfiesAt_substTemplate S S.init ω p β

/-- Class $\mathcal{S}_{\mathrm{K}}$ of all pointed Kripke structures over $V$. -/
@[expose] def classK : Set (PointedKripke.{w, u} V) := Set.univ

@[simp] theorem mem_classK (S : PointedKripke.{w, u} V) : S ∈ classK := trivial

/-- Class $\mathcal{S}_{\mathrm{T}}$ of reflexive pointed Kripke structures over $V$. -/
@[expose] def classT : Set (PointedKripke.{w, u} V) := {S | S.rel.IsRefl}

@[simp, grind =] theorem mem_classT {S : PointedKripke.{w, u} V} :
    S ∈ classT ↔ S.rel.IsRefl := Iff.rfl

/-- Class $\mathcal{S}_{\mathrm{S5}}$ of equivalence-relation pointed Kripke structures. -/
@[expose] def classS5 : Set (PointedKripke.{w, u} V) :=
  {S | S.rel.IsRefl ∧ S.rel.IsSymm ∧ S.rel.IsTrans}

@[simp, grind =] theorem mem_classS5 {S : PointedKripke.{w, u} V} :
    S ∈ classS5 ↔ S.rel.IsRefl ∧ S.rel.IsSymm ∧ S.rel.IsTrans := Iff.rfl

/-- Every $\mathrm{S5}$ pointed Kripke structure is in $\mathcal{S}_{\mathrm{T}}$. -/
theorem classS5_subset_classT : (classS5 : Set (PointedKripke.{w, u} V)) ⊆ classT := fun _ h ↦ h.1

/-- Every $\mathrm{T}$ pointed Kripke structure is in $\mathcal{S}_{\mathrm{K}}$. -/
theorem classT_subset_classK :
    (classT : Set (PointedKripke.{w, u} V)) ⊆ classK := Set.subset_univ _

/-- Re-pointing preserves membership in $\mathcal{S}_{\mathrm{K}}$. -/
theorem withInit_mem_classK (S : PointedKripke.{w, u} V) (w : S.World) :
    S.withInit w ∈ classK := trivial

/-- Re-pointing preserves membership in $\mathcal{S}_{\mathrm{T}}$. -/
theorem withInit_mem_classT {S : PointedKripke.{w, u} V} (hS : S ∈ classT) (w : S.World) :
    S.withInit w ∈ classT := hS

/-- Re-pointing preserves membership in $\mathcal{S}_{\mathrm{S5}}$. -/
theorem withInit_mem_classS5 {S : PointedKripke.{w, u} V} (hS : S ∈ classS5) (w : S.World) :
    S.withInit w ∈ classS5 := hS

/-- Satisfiability of $\varphi$ in a class $\mathcal{S}$ of pointed Kripke structures. -/
@[expose] def SatisfiableIn (𝒮 : Set (PointedKripke.{w, u} V)) (φ : ModalBasisFormula F V) :
    Prop := ∃ S ∈ 𝒮, S.Models φ

/-- Characterization of satisfiability in a structure class `𝒮`. -/
@[simp, grind =] theorem satisfiableIn_iff {𝒮 : Set (PointedKripke.{w, u} V)}
    {φ : ModalBasisFormula F V} : SatisfiableIn 𝒮 φ ↔ ∃ S ∈ 𝒮, S.Models φ := Iff.rfl

/-- Validity $\models_{\mathcal{S}} \varphi$ in a class $\mathcal{S}$ of pointed Kripke models. -/
@[expose] def ValidIn (𝒮 : Set (PointedKripke.{w, u} V)) (φ : ModalBasisFormula F V) : Prop :=
  ∀ S ∈ 𝒮, S.Models φ

/-- Characterization of validity in a structure class `𝒮`. -/
@[simp, grind =] theorem validIn_iff {𝒮 : Set (PointedKripke.{w, u} V)}
    {φ : ModalBasisFormula F V} : ValidIn 𝒮 φ ↔ ∀ S ∈ 𝒮, S.Models φ := Iff.rfl

/-- Entailment $\varphi \models_{\mathcal{S}} \psi$ across possibly distinct bases $F_1, F_2$. -/
@[expose] def EntailsIn (𝒮 : Set (PointedKripke.{w, u} V)) (φ : ModalBasisFormula F₁ V)
    (ψ : ModalBasisFormula F₂ V) : Prop := ∀ S ∈ 𝒮, S.Models φ → S.Models ψ

/-- Characterization of semantic entailment in a structure class `𝒮`. -/
@[simp, grind =] theorem entailsIn_iff {𝒮 : Set (PointedKripke.{w, u} V)}
    {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₂ V} :
    EntailsIn 𝒮 φ ψ ↔ ∀ S ∈ 𝒮, S.Models φ → S.Models ψ := Iff.rfl

/-- Equivalence $\varphi \equiv_{\mathcal{S}} \psi$ across possibly distinct bases $F_1, F_2$. -/
@[expose] def EquivIn (𝒮 : Set (PointedKripke.{w, u} V)) (φ : ModalBasisFormula F₁ V)
    (ψ : ModalBasisFormula F₂ V) : Prop := EntailsIn 𝒮 φ ψ ∧ EntailsIn 𝒮 ψ φ

/-- Pointwise iff characterization of semantic equivalence over `𝒮`. -/
theorem equivIn_iff {𝒮 : Set (PointedKripke.{w, u} V)} {φ : ModalBasisFormula F₁ V}
    {ψ : ModalBasisFormula F₂ V} : EquivIn 𝒮 φ ψ ↔ ∀ S ∈ 𝒮, S.Models φ ↔ S.Models ψ :=
  ⟨fun ⟨h₁, h₂⟩ S hS ↦ ⟨h₁ S hS, h₂ S hS⟩,
    fun h ↦ ⟨fun S hS ↦ (h S hS).mp, fun S hS ↦ (h S hS).mpr⟩⟩

/-- Reflexivity of `EquivIn 𝒮`. -/
theorem EquivIn.refl (𝒮 : Set (PointedKripke.{w, u} V)) (φ : ModalBasisFormula F V) :
    EquivIn 𝒮 φ φ := equivIn_iff.mpr fun _ _ ↦ Iff.rfl

section EquivInProps
variable {𝒮 : Set (PointedKripke.{w, u} V)}

/-- Symmetry of `EquivIn 𝒮`. -/
theorem EquivIn.symm {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₂ V}
    (h : EquivIn 𝒮 φ ψ) : EquivIn 𝒮 ψ φ := ⟨h.2, h.1⟩

/-- Transitivity of `EquivIn 𝒮`. -/
theorem EquivIn.trans {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₂ V}
    {χ : ModalBasisFormula F₃ V} (h₁ : EquivIn 𝒮 φ ψ) (h₂ : EquivIn 𝒮 ψ χ) : EquivIn 𝒮 φ χ :=
  equivIn_iff.mpr fun S hS ↦ (equivIn_iff.mp h₁ S hS).trans (equivIn_iff.mp h₂ S hS)

/-- Basis widening on the left preserves `EquivIn 𝒮`. -/
theorem EquivIn.castLE_left {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₃ V}
    (hF : F₁ ⊆ F₂) (h : EquivIn 𝒮 φ ψ) : EquivIn 𝒮 (φ.castLE hF) ψ :=
  equivIn_iff.mpr fun S hS ↦ (models_castLE S hF φ).trans (equivIn_iff.mp h S hS)

/-- Basis widening on the right preserves `EquivIn 𝒮`. -/
theorem EquivIn.castLE_right {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₂ V}
    (hF : F₂ ⊆ F₃) (h : EquivIn 𝒮 φ ψ) : EquivIn 𝒮 φ (ψ.castLE hF) :=
  equivIn_iff.mpr fun S hS ↦ (equivIn_iff.mp h S hS).trans (models_castLE S hF ψ).symm

end EquivInProps

/-- `EquivIn` is antitonic with respect to inclusion of structure classes. -/
theorem EquivIn.anti_class {𝒮₁ 𝒮₂ : Set (PointedKripke.{w, u} V)} (hsub : 𝒮₁ ⊆ 𝒮₂)
    {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₂ V} (h : EquivIn 𝒮₂ φ ψ) :
    EquivIn 𝒮₁ φ ψ := equivIn_iff.mpr fun S hS ↦ equivIn_iff.mp h S (hsub hS)

/-- A class $\mathcal{S}$ is world-closed if re-pointing any $S \in \mathcal{S}$ stays in
$\mathcal{S}$. -/
@[expose] def IsWorldClosed (𝒮 : Set (PointedKripke.{w, u} V)) : Prop :=
  ∀ S ∈ 𝒮, ∀ w : S.World, S.withInit w ∈ 𝒮

/-- `classK` is world-closed. -/
theorem isWorldClosed_classK : IsWorldClosed (classK : Set (PointedKripke.{w, u} V)) :=
  fun S _ w ↦ withInit_mem_classK S w

/-- `classT` is world-closed. -/
theorem isWorldClosed_classT : IsWorldClosed (classT : Set (PointedKripke.{w, u} V)) :=
  fun _ hS w ↦ withInit_mem_classT hS w

/-- `classS5` is world-closed. -/
theorem isWorldClosed_classS5 : IsWorldClosed (classS5 : Set (PointedKripke.{w, u} V)) :=
  fun _ hS w ↦ withInit_mem_classS5 hS w

section WorldClosedCongr
variable {𝒮 : Set (PointedKripke.{w, u} V)} (h𝒮 : IsWorldClosed 𝒮)
include h𝒮

/-- Over a world-closed class `𝒮`, `EquivIn 𝒮` coincides with equivalence at all worlds. -/
theorem equivIn_iff_forall_satisfiesAt {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₂ V} :
    EquivIn 𝒮 φ ψ ↔ ∀ S ∈ 𝒮, ∀ w : S.World, S.SatisfiesAt w φ ↔ S.SatisfiesAt w ψ :=
  equivIn_iff.trans ⟨fun h S hS w ↦ by simpa using h (S.withInit w) (h𝒮 S hS w),
    fun h S hS ↦ h S hS S.init⟩

/-- `EquivIn 𝒮` over a world-closed class is a congruence for $\Diamond$. -/
theorem EquivIn.dia {φ : ModalBasisFormula F₁ V} {ψ : ModalBasisFormula F₂ V}
    (h : EquivIn 𝒮 φ ψ) : EquivIn 𝒮 (.dia φ) (.dia ψ) := by
  rw [equivIn_iff_forall_satisfiesAt h𝒮] at h ⊢
  exact fun S hS _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ h S hS v

/-- `EquivIn 𝒮` over a world-closed class is a congruence for any Boolean connective `f`. -/
theorem EquivIn.app {f : BooleanOp} (hf₁ : f ∈ F₁) (hf₂ : f ∈ F₂)
    {a₁ : Fin f.arity → ModalBasisFormula F₁ V} {a₂ : Fin f.arity → ModalBasisFormula F₂ V}
    (h : ∀ i, EquivIn 𝒮 (a₁ i) (a₂ i)) : EquivIn 𝒮 (.app f hf₁ a₁) (.app f hf₂ a₂) :=
  (equivIn_iff_forall_satisfiesAt h𝒮).mpr fun S hS w ↦
    boolOp_decide_iff fun i ↦ (equivIn_iff_forall_satisfiesAt h𝒮).mp (h i) S hS w

/-- `EquivIn 𝒮` over a world-closed class is preserved by simultaneous substitution. -/
theorem EquivIn.bindVar (φ : ModalBasisFormula F V) {σ₁ σ₂ : V → ModalBasisFormula F V}
    (hσ : ∀ p ∈ φ.vars, EquivIn 𝒮 (σ₁ p) (σ₂ p)) : EquivIn 𝒮 (φ.bindVar σ₁) (φ.bindVar σ₂) :=
  (equivIn_iff_forall_satisfiesAt h𝒮).mpr fun S hS w ↦ by
    simp only [satisfiesAt_bindVar]
    exact satisfiesAt_withVal_congr S
      (fun p hp ↦ Set.ext fun v ↦ (equivIn_iff_forall_satisfiesAt h𝒮).mp (hσ p hp) S hS v) w

/-- `EquivIn 𝒮` over a world-closed class is preserved by single-variable substitution. -/
theorem EquivIn.substSingle (φ : ModalBasisFormula F V) (x : V) {β₁ β₂ : ModalBasisFormula F V}
    (hβ : EquivIn 𝒮 β₁ β₂) : EquivIn 𝒮 (φ.substSingle x β₁) (φ.substSingle x β₂) :=
  EquivIn.bindVar h𝒮 φ fun q _ ↦ by
    classical split_ifs <;> [exact hβ; exact EquivIn.refl 𝒮 (.var q)]

/-- `EquivIn 𝒮` over a world-closed class is preserved by template substitution. -/
theorem EquivIn.substTemplate {k : ℕ} (ω : PropBasisFormula G V) (p : Fin k → V)
    {β₁ β₂ : Fin k → ModalBasisFormula G V} (hβ : ∀ j, EquivIn 𝒮 (β₁ j) (β₂ j)) :
    EquivIn 𝒮 (ModalBasisFormula.substTemplate ω p β₁) (ModalBasisFormula.substTemplate ω p β₂) :=
  EquivIn.bindVar h𝒮 (ModalBasisFormula.ofProp ω) fun q _ ↦ by
    classical split_ifs with hex <;> [exact hβ hex.choose; exact EquivIn.refl 𝒮 (.var q)]

end WorldClosedCongr

/-- Propositional equivalence lifts via `ofProp` to `EquivIn` over any structure class `𝒮`. -/
theorem equivIn_ofProp_of_equiv (𝒮 : Set (PointedKripke.{w, u} V))
    {ω₁ : PropBasisFormula F₁ V} {ω₂ : PropBasisFormula F₂ V} (h : PropBasisFormula.Equiv ω₁ ω₂) :
    EquivIn 𝒮 (ModalBasisFormula.ofProp ω₁) (ModalBasisFormula.ofProp ω₂) :=
  equivIn_iff.mpr fun _ _ ↦ by simp [h _]

/-- Template substitution of an `opTuple`-equivalent propositional formula matches `app`. -/
theorem equivIn_substTemplate_of_equiv (𝒮 : Set (PointedKripke.{w, u} V)) {f : BooleanOp}
    (hf : f ∈ F) {ω : PropBasisFormula G V} {p : Fin f.arity → V} (hp : Function.Injective p)
    (hω : PropBasisFormula.Equiv ω (PropBasisFormula.opTuple f hf p))
    (β : Fin f.arity → ModalBasisFormula G V) {args : Fin f.arity → ModalBasisFormula F V}
    (hβ : ∀ S ∈ 𝒮, ∀ i, S.Models (β i) ↔ S.Models (args i)) :
    EquivIn 𝒮 (ModalBasisFormula.substTemplate ω p β) (.app f hf args) :=
  equivIn_iff.mpr fun S hS ↦ by
    classical rw [models_substTemplate, hω _, PropBasisFormula.eval_opTuple, models_app]
    refine iff_of_eq (congrArg (f · = true) (funext fun i ↦ decide_eq_decide.mpr ?_))
    split_ifs with hex
    · rw [hp hex.choose_spec]; exact hβ S hS i
    · exact absurd ⟨i, rfl⟩ hex

/-- Self-template substitution of an `opTuple`-equivalent propositional formula matches `app`. -/
theorem equivIn_substTemplate_app_self (𝒮 : Set (PointedKripke.{w, u} V)) {f : BooleanOp}
    (hf : f ∈ G) {ω : PropBasisFormula G V} {p : Fin f.arity → V} (hp : Function.Injective p)
    (hω : PropBasisFormula.Equiv ω (PropBasisFormula.opTuple f hf p))
    (β : Fin f.arity → ModalBasisFormula G V) :
    EquivIn 𝒮 (ModalBasisFormula.substTemplate ω p β) (.app f hf β) :=
  equivIn_substTemplate_of_equiv 𝒮 hf hp hω β fun _ _ _ ↦ Iff.rfl

/-- Over a world-closed class `𝒮`, substituting a template realizing `f` recovers `.app f hf args`.
-/
theorem equivIn_substTemplate_app_of_semFun_eq {𝒮 : Set (PointedKripke.{w, u} V)}
    (h𝒮 : IsWorldClosed 𝒮) {f : BooleanOp} (hf : f ∈ F) {ω : PropBasisFormula G V}
    {p : Fin f.arity → V} (hp : Function.Injective p) (hvars : ω.vars ⊆ Set.range p)
    (hsem : ω.semFun p = f) {β : Fin f.arity → ModalBasisFormula G V}
    {args : Fin f.arity → ModalBasisFormula F V} (hβ : ∀ i, EquivIn 𝒮 (β i) (args i)) :
    EquivIn 𝒮 (ModalBasisFormula.substTemplate ω p β) (.app f hf args) := by
  have hω : PropBasisFormula.Equiv ω (PropBasisFormula.opTuple f hf p) :=
    (PropBasisFormula.semFun_eq_iff_equiv hp hvars (by simp)).mp (funext fun a ↦ by
      rw [hsem, PropBasisFormula.semFun_apply, PropBasisFormula.eval_opTuple]
      exact congrArg f (funext fun i ↦ (PropBasisFormula.tupleVal_apply hp a i).symm))
  exact equivIn_substTemplate_of_equiv 𝒮 hf hp hω β fun S hS i ↦
    (equivIn_iff_forall_satisfiesAt h𝒮).mp (hβ i) S hS S.init

end PointedKripke

namespace SetRel
universe w₁ w₂ u

/-- Bounded-morphism invariance for $\mathrm{ML}[F](V)$ over pointed Kripke structures. -/
theorem IsBoundedMorphism.satisfiesAt_iff {V : Type u} {F : Set BooleanOp}
    {S₁ : PointedKripke.{w₁, u} V} {S₂ : PointedKripke.{w₂, u} V} {h : S₁.World → S₂.World}
    (hh : S₁.rel.IsBoundedMorphism S₁.val S₂.rel S₂.val h) (w : S₁.World)
    (φ : ModalBasisFormula F V) : S₁.SatisfiesAt w φ ↔ S₂.SatisfiesAt (h w) φ := by
  induction φ generalizing w with
  | var p => exact hh.val_iff p w
  | app f _ _ ih =>
    classical
    exact iff_of_eq (congrArg (f · = true) (funext fun i ↦ decide_eq_decide.mpr (ih i w)))
  | dia _ ih =>
    simp only [PointedKripke.satisfiesAt_dia]
    refine ⟨fun ⟨v, hv, hφ⟩ ↦ ⟨h v, hh.forth hv, (ih v).mp hφ⟩, fun ⟨u, hu, hφ⟩ ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := hh.back hu; exact ⟨v, hv, (ih v).mpr hφ⟩

end SetRel

namespace PointedKripke
universe w u
variable {V : Type u} {F : Set BooleanOp}

/-- `ModalBasisFormula.toModalFormula` preserves and reflects world satisfaction. -/
theorem satisfiesAt_iff_toModalFormula (S : PointedKripke.{w, u} V) (w : S.World)
    (φ : ModalBasisFormula BooleanOp.deMorganBasis V) :
    S.SatisfiesAt w φ ↔ φ.toModalFormula.Satisfies S.rel S.val w := by
  induction φ generalizing w with
  | var _ => rfl | dia _ ih => simp [ih]
  | app f hf a ih =>
    rcases BooleanOp.mem_deMorganBasis_iff.mp hf with rfl | rfl | rfl | rfl | rfl
    · rw [show ModalBasisFormula.app BooleanOp.neg hf a =
          ModalBasisFormula.neg hf (a ⟨0, by decide⟩) from
        congrArg _ (funext fun i ↦ by fin_cases i; rfl)]
      simpa using not_congr (ih ⟨0, by decide⟩ w)
    · rw [show ModalBasisFormula.app BooleanOp.conj hf a =
          ModalBasisFormula.conj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) from
        congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)]
      simpa using and_congr (ih ⟨0, by decide⟩ w) (ih ⟨1, by decide⟩ w)
    · rw [show ModalBasisFormula.app BooleanOp.disj hf a =
          ModalBasisFormula.disj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) from
        congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)]
      simpa using or_congr (ih ⟨0, by decide⟩ w) (ih ⟨1, by decide⟩ w)
    · rw [show ModalBasisFormula.app BooleanOp.verum hf a = ModalBasisFormula.verum hf from
        congrArg _ (funext fun i ↦ Fin.elim0 i)]
      simp
    · rw [show ModalBasisFormula.app BooleanOp.falsum hf a = ModalBasisFormula.falsum hf from
        congrArg _ (funext fun i ↦ Fin.elim0 i)]
      simp

/-- `ModalBasisFormula.ofModalFormula` preserves and reflects world satisfaction. -/
theorem satisfies_iff_ofModalFormula (S : PointedKripke.{w, u} V) (w : S.World)
    (ψ : ModalFormula V) :
    ψ.Satisfies S.rel S.val w ↔ S.SatisfiesAt w (ModalBasisFormula.ofModalFormula ψ) := by
  induction ψ generalizing w with
  | var _ => rfl
  | top | bot => simp [ModalBasisFormula.ofModalFormula]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ModalBasisFormula.ofModalFormula, ih₁ w, ih₂ w]
  | neg _ ih => simp [ModalBasisFormula.ofModalFormula, ih w]
  | dia _ ih => simp [ModalBasisFormula.ofModalFormula, ih]
  | box _ ih =>
    simp only [ModalFormula.satisfies_box, ModalBasisFormula.ofModalFormula, satisfiesAt_neg,
      satisfiesAt_dia]; push Not; exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v

/-- $\mathrm{S5}$ accessibility invariance of $\Diamond\chi$ along $(v, w) \in R$. -/
theorem satisfiesAt_dia_iff_of_mem_rel {S : PointedKripke.{w, u} V} (hS : S ∈ classS5)
    {v w : S.World} (hvw : (v, w) ∈ S.rel) (χ : ModalBasisFormula F V) :
    S.SatisfiesAt v (.dia χ) ↔ S.SatisfiesAt w (.dia χ) := by
  have : S.rel.IsSymm := hS.2.1; have : S.rel.IsTrans := hS.2.2
  exact ⟨fun ⟨u, hvu, hχ⟩ ↦ ⟨u, S.rel.trans (S.rel.symm hvw) hvu, hχ⟩,
    fun ⟨u, hwu, hχ⟩ ↦ ⟨u, S.rel.trans hvw hwu, hχ⟩⟩

end PointedKripke

namespace ModalBasisFormula
universe w u

private inductive S5UnaryForm | id | neg | dia | negDia | diaNeg | negDiaNeg

private def S5UnaryForm.apply {V : Type u} (op : S5UnaryForm)
    (lam : ModalBasisFormula BooleanOp.deMorganBasis V) :
    ModalBasisFormula BooleanOp.deMorganBasis V :=
  let mkNeg := ModalBasisFormula.neg BooleanOp.neg_mem_deMorganBasis
  match op with
  | .id => lam | .neg => mkNeg lam | .dia => .dia lam
  | .negDia => mkNeg (.dia lam) | .diaNeg => .dia (mkNeg lam)
  | .negDiaNeg => mkNeg (.dia (mkNeg lam))

private def S5UnaryForm.ofNeg : S5UnaryForm → S5UnaryForm
  | .id => .neg | .neg => .id | .dia => .negDia | .negDia => .dia
  | .diaNeg => .negDiaNeg | .negDiaNeg => .diaNeg

private def S5UnaryForm.ofDia : S5UnaryForm → S5UnaryForm
  | .id => .dia | .neg => .diaNeg | .dia => .dia | .negDia => .negDia
  | .diaNeg => .diaNeg | .negDiaNeg => .negDiaNeg

private lemma s5_dia_dia {V : Type u} {S : PointedKripke.{w, u} V}
    (hS : S ∈ PointedKripke.classS5) (x : S.World)
    (χ : ModalBasisFormula BooleanOp.deMorganBasis V) :
    S.SatisfiesAt x (.dia χ) ↔ S.SatisfiesAt x (.dia (.dia χ)) := by
  have : S.rel.IsRefl := hS.1; have : S.rel.IsTrans := hS.2.2
  exact ⟨fun ⟨v, hxv, hχ⟩ ↦ ⟨x, S.rel.refl x, v, hxv, hχ⟩,
    fun ⟨v, hxv, y, hvy, hχ⟩ ↦ ⟨y, S.rel.trans hxv hvy, hχ⟩⟩

private lemma s5_dia_neg_dia {V : Type u} {S : PointedKripke.{w, u} V}
    (hS : S ∈ PointedKripke.classS5) (x : S.World)
    (χ : ModalBasisFormula BooleanOp.deMorganBasis V) :
    S.SatisfiesAt x (neg BooleanOp.neg_mem_deMorganBasis (.dia χ)) ↔
      S.SatisfiesAt x (.dia (neg BooleanOp.neg_mem_deMorganBasis (.dia χ))) := by
  have : S.rel.IsRefl := hS.1
  refine ⟨fun hn ↦ ⟨x, S.rel.refl x, hn⟩, fun ⟨_, hxv, hn⟩ ↦
    (PointedKripke.satisfiesAt_neg _ _ _ _).mpr fun hx ↦ ?_⟩
  exact (PointedKripke.satisfiesAt_neg _ _ _ _).mp hn
    ((PointedKripke.satisfiesAt_dia_iff_of_mem_rel hS hxv χ).mp hx)

private lemma leafCount_ne_one_of_arity_two {F : Set BooleanOp} {V : Type u} {f : BooleanOp}
    (hf2 : f.arity = 2) (hf : f ∈ F) (a : Fin f.arity → ModalBasisFormula F V) :
    (app f hf a).leafCount ≠ 1 := by
  rw [leafCount_app, ite_eq_right_iff.mpr fun h0 ↦ absurd (h0.symm.trans hf2) (by decide)]
  have hsum := Finset.add_le_sum (f := fun i ↦ (a i).leafCount) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (⟨0, by omega⟩ : Fin f.arity)) (Finset.mem_univ ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])
  have h0 := one_le_leafCount (a ⟨0, by omega⟩); have h1 := one_le_leafCount (a ⟨1, by omega⟩)
  omega

private lemma exists_s5UnaryForm.{v, z} {V : Type z}
    (φ : ModalBasisFormula BooleanOp.extDeMorganBasis V) (hleaf : φ.leafCount = 1) :
    ∃ (lam : ModalBasisFormula BooleanOp.deMorganBasis V) (op : S5UnaryForm),
      lam.depth = 0 ∧ lam.leafCount = 1 ∧ lam.diaCount = 0 ∧
        (φ.diaCount = 0 → op = .id ∨ op = .neg) ∧
        PointedKripke.EquivIn (PointedKripke.classS5 : Set (PointedKripke.{v, z} V))
          ((op.apply lam).castLE BooleanOp.deMorganBasis_subset_extDeMorganBasis) φ := by
  induction φ with
  | var p =>
    exact ⟨.var p, .id, rfl, rfl, rfl, fun _ ↦ Or.inl rfl, PointedKripke.EquivIn.refl _ _⟩
  | dia α ih =>
    obtain ⟨lam, op, hd, hl, hdia, _, heq⟩ := ih hleaf
    refine ⟨lam, op.ofDia, hd, hl, hdia, fun h ↦ by simp at h, ?_⟩
    rw [PointedKripke.equivIn_iff_forall_satisfiesAt PointedKripke.isWorldClosed_classS5] at heq ⊢
    intro S hS x; rw [PointedKripke.satisfiesAt_castLE]
    have hs5 : S.SatisfiesAt x (op.ofDia.apply lam) ↔ S.SatisfiesAt x (.dia (op.apply lam)) := by
      cases op <;> first | rfl | exact s5_dia_dia hS x _ | exact s5_dia_neg_dia hS x _
    rw [hs5, PointedKripke.satisfiesAt_dia, PointedKripke.satisfiesAt_dia]
    exact exists_congr fun w ↦ and_congr_right fun _ ↦
      (PointedKripke.satisfiesAt_castLE S w _ _).symm.trans (heq S hS w)
  | app f hf a ih =>
    rcases BooleanOp.mem_extDeMorganBasis_iff.mp hf with hdm | rfl
    · rcases BooleanOp.mem_deMorganBasis_iff.mp hdm with rfl | rfl | rfl | rfl | rfl
      · have ha : a = fun _ : Fin 1 ↦ a ⟨0, by decide⟩ := funext fun i ↦ by fin_cases i; rfl
        rw [ha, show app BooleanOp.neg hf _ = neg hf (a ⟨0, by decide⟩) from rfl] at hleaf ⊢
        obtain ⟨lam, op, hd, hl, hdia, hop0, heq⟩ := ih ⟨0, by decide⟩ (by simpa using hleaf)
        refine ⟨lam, op.ofNeg, hd, hl, hdia, fun h0 ↦ ?_, ?_⟩
        · rcases hop0 (by simpa using h0) with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
        · rw [PointedKripke.equivIn_iff_forall_satisfiesAt
            PointedKripke.isWorldClosed_classS5] at heq ⊢
          intro S hS x; rw [PointedKripke.satisfiesAt_castLE]
          have hneg :
              S.SatisfiesAt x (op.ofNeg.apply lam) ↔ ¬ S.SatisfiesAt x (op.apply lam) := by
            cases op <;> simp [S5UnaryForm.ofNeg, S5UnaryForm.apply]
          rw [hneg, PointedKripke.satisfiesAt_neg]
          exact not_congr ((PointedKripke.satisfiesAt_castLE S x _ _).symm.trans (heq S hS x))
      · exact absurd hleaf (leafCount_ne_one_of_arity_two BooleanOp.arity_conj _ _)
      · exact absurd hleaf (leafCount_ne_one_of_arity_two BooleanOp.arity_disj _ _)
      · rw [show app BooleanOp.verum hf a = verum hf from congrArg _ (funext fun i ↦ Fin.elim0 i)]
        exact ⟨verum BooleanOp.verum_mem_deMorganBasis, .id, rfl, rfl, rfl, fun _ ↦ Or.inl rfl,
          PointedKripke.EquivIn.refl _ _⟩
      · rw [show app BooleanOp.falsum hf a = falsum hf from
          congrArg _ (funext fun i ↦ Fin.elim0 i)]
        exact ⟨falsum BooleanOp.falsum_mem_deMorganBasis, .id, rfl, rfl, rfl, fun _ ↦ Or.inl rfl,
          PointedKripke.EquivIn.refl _ _⟩
    · exact absurd hleaf (leafCount_ne_one_of_arity_two BooleanOp.arity_biimp _ _)

/-- $\mathrm{S5}$ unary prefix reduction: every
$\varphi \in \mathrm{ML}[\mathrm{DMor}_\leftrightarrow](V)$ with $\|\varphi\| = 1$ is
$\mathcal{S}_{\mathrm{S5}}$-equivalent to some $\psi \in \mathrm{ML}[\mathrm{DMor}](V)$ of depth
at most $3$ (and of $\Diamond$-count $0$ and depth at most $1$ whenever
$|\varphi|_\Diamond = 0$). -/
theorem exists_equivIn_classS5_depth_le_three.{v, z} {V : Type z}
    (φ : ModalBasisFormula BooleanOp.extDeMorganBasis V) (hleaf : φ.leafCount = 1) :
    ∃ ψ : ModalBasisFormula BooleanOp.deMorganBasis V,
      PointedKripke.EquivIn (PointedKripke.classS5 : Set (PointedKripke.{v, z} V))
        (ψ.castLE BooleanOp.deMorganBasis_subset_extDeMorganBasis) φ ∧
      ψ.depth ≤ 3 ∧ ψ.leafCount = 1 ∧ (φ.diaCount = 0 → ψ.diaCount = 0 ∧ ψ.depth ≤ 1) := by
  obtain ⟨lam, op, hd, hl, hdia, hop0, heq⟩ := exists_s5UnaryForm.{v, z} φ hleaf
  refine ⟨op.apply lam, heq, ?_, ?_, fun h0 ↦ ?_⟩
  · cases op <;> simp [S5UnaryForm.apply, hd]
  · cases op <;> simp [S5UnaryForm.apply, hl]
  · rcases hop0 h0 with rfl | rfl <;> simp [S5UnaryForm.apply, hd, hdia]

end ModalBasisFormula
