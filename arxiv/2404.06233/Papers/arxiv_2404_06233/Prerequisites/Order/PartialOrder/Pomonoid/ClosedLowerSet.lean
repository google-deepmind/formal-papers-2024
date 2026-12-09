module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Atkey, Wen Kokke, "A Semantic Proof
   of Generalised Cut Elimination for Deep Inference", arXiv:2404.06233,
   https://arxiv.org/abs/2404.06233, DOI: https://doi.org/10.46298/entics.14870. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06233.Prerequisites.Order.PartialOrder.Pomonoid.Day
public import Mathlib.Order.Closure
public import Mathlib.Order.Fin.Basic

/-!
# $+$-Closed Lower Sets, Inductive Closure, Lattice Structure, and Pomonoid Lifting

This module develops $+$-closed lower sets on a partial order `α` equipped with a monotone
binary operation `op : α → α → α` (not assumed associative, commutative, or unital), their
inductive binary-tree closure operator `PaperLib.ClosedLowerSet.alpha`, complete-lattice structure,
and lifting theorems for distributive and duoidal Day pomonoids.

## Main definitions

- `PaperLib.LowerSet.IsOpClosed`, `PaperLib.ClosedLowerSet`, `PaperLib.ClosedLowerSet.forget`:
  predicate for `op`-closed lower sets, bundled carrier with `SetLike`, `PartialOrder`,
  `SemilatticeInf`, `OrderTop`, and `OrderBot` instances, and forgetful order embedding.
- `PaperLib.OpTree`, `PaperLib.OpTree.eval`, `PaperLib.OpTree.mulRight`, `PaperLib.OpTree.mul`:
  finite nonempty binary `op`-trees, recursive evaluation, and tree multiplication.
- `PaperLib.ClosedLowerSet.alpha`, `PaperLib.ClosedLowerSet.alphaOrderHom`,
  `PaperLib.ClosedLowerSet.galoisInsertionAlphaForget`, `PaperLib.ClosedLowerSet.opClosure`:
  inductive closure operator and Galois insertion into `LowerSet α`.
- `PaperLib.ClosedLowerSet.sup`, `PaperLib.ClosedLowerSet.sSup`,
  `PaperLib.ClosedLowerSet.completeLattice`, `PaperLib.ClosedLowerSet.eta`,
  `PaperLib.ClosedLowerSet.etaOrderHom`: complete-lattice structure and principal embedding.
- `PaperLib.ClosedLowerSet.dayMul`, `PaperLib.ClosedLowerSet.dayOne`,
  `PaperLib.ClosedLowerSet.dayHimp`, `PaperLib.ClosedLowerSet.distribDay`,
  `PaperLib.ClosedLowerSet.distribDayResiduated`: distributive commutative Day lifting.
- `PaperLib.ClosedLowerSet.duoidalDayMul`, `PaperLib.ClosedLowerSet.duoidalDayOne`,
  `PaperLib.ClosedLowerSet.duoidalDay`: duoidal Day pomonoid lifting.

## Main results

- `PaperLib.LowerSet.isOpClosed_iic_of_op_self_le`, `PaperLib.ClosedLowerSet.alpha_le_iff`,
  `PaperLib.ClosedLowerSet.alpha_sup`, `PaperLib.ClosedLowerSet.alpha_sSup`: closure
  adjunction and join preservation.
- `PaperLib.ClosedLowerSet.eta_op_le_sup`, `PaperLib.ClosedLowerSet.toLowerSet_eta_of_op_self_le`,
  `PaperLib.ClosedLowerSet.eta_of_op_self_le`: subadditivity and principality criteria for `eta`.
- `PaperLib.ClosedLowerSet.alpha_dayMul_alpha`, `PaperLib.ClosedLowerSet.eta_distribDay_mul`,
  `PaperLib.ClosedLowerSet.eta_distribDay_one`, `PaperLib.ClosedLowerSet.dayMul_sSup_left`,
  `PaperLib.ClosedLowerSet.dayMul_sSup_right`: distributive Day lifting and join distributivity.
- `PaperLib.ClosedLowerSet.eta_duoidalDay_mul_le`, `PaperLib.ClosedLowerSet.eta_duoidalDay_one`,
  `PaperLib.ClosedLowerSet.dayOne_eq_duoidalDayOne`,
  `PaperLib.ClosedLowerSet.isDuoidal_distribDay_duoidalDay`: duoidal Day lifting and
  preservation of `PaperLib.IsDuoidal`.
- `PaperLib.ClosedLowerSet.bool_one_op_sharpness`: sharpness of the unit-closure hypothesis.

## References

* B. Day, *On closed categories of functors*, Reports of the Midwest Category Seminar IV, Lecture
  Notes in Mathematics, vol. 137, Springer, 1970, pp. 1–38.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, vol. 151, Elsevier,
  2007.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  vol. 29, American Mathematical Society, 2010.
-/

public section

namespace PaperLib

/-! ### $+$-Closed Lower Sets -/

namespace LowerSet

section OpClosedPredicate

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- A lower set `F : LowerSet α` is `op`-closed if `x ∈ F` and `y ∈ F` imply `op x y ∈ F`. -/
@[expose]
def IsOpClosed (op : α → α → α) (F : _root_.LowerSet α) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ F → y ∈ F → op x y ∈ F

/-- Definitional presentation of `LowerSet.IsOpClosed`. -/
lemma isOpClosed_def (op : α → α → α) (F : _root_.LowerSet α) :
    IsOpClosed op F = (∀ ⦃x y : α⦄, x ∈ F → y ∈ F → op x y ∈ F) := rfl

/-- Characterization of `LowerSet.IsOpClosed`. -/
@[grind =] lemma isOpClosed_iff (op : α → α → α) (F : _root_.LowerSet α) :
    IsOpClosed op F ↔ ∀ ⦃x y : α⦄, x ∈ F → y ∈ F → op x y ∈ F := Iff.rfl

/-- The top lower set `⊤` is `op`-closed for every binary operation `op`. -/
lemma isOpClosed_top (op : α → α → α) : IsOpClosed op (⊤ : _root_.LowerSet α) :=
  fun _ _ _ _ ↦ _root_.LowerSet.mem_top

/-- The empty lower set `⊥` is vacuously `op`-closed for every binary operation `op`. -/
lemma isOpClosed_bot (op : α → α → α) : IsOpClosed op (⊥ : _root_.LowerSet α) :=
  fun _ _ hx _ ↦ False.elim (_root_.LowerSet.notMem_bot hx)

/-- Binary intersection of `op`-closed lower sets is `op`-closed. -/
lemma IsOpClosed.inf {F G : _root_.LowerSet α} (hF : IsOpClosed op F) (hG : IsOpClosed op G) :
    IsOpClosed op (F ⊓ G) := by
  intro x y hx hy
  rw [_root_.LowerSet.mem_inf_iff] at hx hy ⊢
  exact ⟨hF hx.1 hy.1, hG hx.2 hy.2⟩

/-- Arbitrary intersection of `op`-closed lower sets is `op`-closed. -/
lemma isOpClosed_sInf {S : Set (_root_.LowerSet α)} (hS : ∀ F ∈ S, IsOpClosed op F) :
    IsOpClosed op (sInf S) := by
  intro x y hx hy
  rw [_root_.LowerSet.mem_sInf_iff] at hx hy ⊢
  intro F hF
  exact hS F hF (hx F hF) (hy F hF)

/-- Indexed intersection of `op`-closed lower sets is `op`-closed. -/
lemma isOpClosed_iInf {ι : Sort*} {f : ι → _root_.LowerSet α}
    (hf : ∀ i, IsOpClosed op (f i)) :
    IsOpClosed op (⨅ i, f i) := by
  intro x y hx hy
  rw [_root_.LowerSet.mem_iInf_iff] at hx hy ⊢
  intro i
  exact hf i (hx i) (hy i)

/-- A principal lower set `LowerSet.Iic x` is `op`-closed whenever `op` is monotone in both
arguments and `op x x ≤ x`. -/
lemma isOpClosed_iic_of_op_self_le (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {x : α} (hxx : op x x ≤ x) : IsOpClosed op (_root_.LowerSet.Iic x) := by
  intro a b ha hb
  rw [_root_.LowerSet.mem_Iic_iff] at ha hb ⊢
  exact (hop ha hb).trans hxx

end OpClosedPredicate

end LowerSet

/-! ### Carrier, Order, Forgetful Embedding, and Meet Structure -/

/-- A lower set on a partial order `α` that is closed under a binary operation `op : α → α → α`. -/
@[ext]
structure ClosedLowerSet {α : Type*} [PartialOrder α] (op : α → α → α) where
  /-- Underlying lower set in `LowerSet α`. -/
  toLowerSet : LowerSet α
  /-- Closure under `op`. -/
  op_closed' : LowerSet.IsOpClosed op toLowerSet

namespace ClosedLowerSet

section BasicCarrier

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- `SetLike` instance viewing a `ClosedLowerSet op` as a subset of `α`. -/
instance instSetLike : SetLike (ClosedLowerSet op) α where
  coe F := (F.toLowerSet : Set α)
  coe_injective _ _ h := ClosedLowerSet.ext (SetLike.coe_injective h)

/-- Underlying carrier set coincides with `(F.toLowerSet : Set α)`. -/
@[simp, grind =] lemma coe_toLowerSet (F : ClosedLowerSet op) :
    ((F.toLowerSet : LowerSet α) : Set α) = (F : Set α) := rfl

/-- Membership in `F : ClosedLowerSet op` coincides with membership in `F.toLowerSet`. -/
@[simp, grind =] lemma mem_toLowerSet {F : ClosedLowerSet op} {x : α} :
    x ∈ F.toLowerSet ↔ x ∈ F := Iff.rfl

/-- Membership criterion for `ClosedLowerSet.mk`. -/
@[simp] lemma mem_mk {F : LowerSet α} (hF : LowerSet.IsOpClosed op F) {x : α} :
    x ∈ (⟨F, hF⟩ : ClosedLowerSet op) ↔ x ∈ F := Iff.rfl

/-- Injectivity of `ClosedLowerSet.toLowerSet`. -/
lemma toLowerSet_injective : Function.Injective (toLowerSet (α := α) (op := op)) :=
  fun _ _ h ↦ ClosedLowerSet.ext h

/-- Downward closure of a `ClosedLowerSet op`. -/
lemma lower (F : ClosedLowerSet op) : IsLowerSet (F : Set α) := F.toLowerSet.lower

/-- Elements of `F : ClosedLowerSet op` are closed under `op`. -/
lemma op_closed (F : ClosedLowerSet op) : LowerSet.IsOpClosed op F.toLowerSet := F.op_closed'

/-- Application form of `op`-closure for `ClosedLowerSet op`. -/
lemma op_mem {F : ClosedLowerSet op} {x y : α} (hx : x ∈ F) (hy : y ∈ F) : op x y ∈ F :=
  F.op_closed hx hy

/-- Partial order on `ClosedLowerSet op` induced by inclusion of lower sets. -/
instance instPartialOrder : PartialOrder (ClosedLowerSet op) :=
  PartialOrder.lift toLowerSet toLowerSet_injective

/-- Order characterization via underlying lower sets. -/
@[grind =] lemma le_def (F G : ClosedLowerSet op) : F ≤ G ↔ F.toLowerSet ≤ G.toLowerSet := Iff.rfl

/-- Constructor characterization of `≤` on `ClosedLowerSet op`. -/
@[simp, grind =] lemma mk_le_mk {F G : LowerSet α} (hF : LowerSet.IsOpClosed op F)
    (hG : LowerSet.IsOpClosed op G) :
    (⟨F, hF⟩ : ClosedLowerSet op) ≤ ⟨G, hG⟩ ↔ F ≤ G := Iff.rfl

/-- Subset characterization of `≤` on `ClosedLowerSet op`. -/
@[simp, grind =] lemma coe_subset_coe (F G : ClosedLowerSet op) :
    (F : Set α) ⊆ (G : Set α) ↔ F ≤ G := Iff.rfl

/-- The forgetful order embedding `U : ClosedLowerSet op ↪o LowerSet α`. -/
@[expose]
def forget (op : α → α → α) : ClosedLowerSet op ↪o LowerSet α where
  toFun := toLowerSet
  inj' := toLowerSet_injective
  map_rel_iff' := Iff.rfl

/-- Definitional presentation of `ClosedLowerSet.forget`. -/
lemma forget_def (op : α → α → α) :
    forget op = ⟨⟨toLowerSet, toLowerSet_injective⟩, Iff.rfl⟩ := rfl

/-- Application of `ClosedLowerSet.forget op` returns `F.toLowerSet`. -/
@[simp, grind =] lemma forget_apply (F : ClosedLowerSet op) :
    forget op F = F.toLowerSet := rfl

/-- Greatest element `⊤` in `ClosedLowerSet op` (the full set `⊤ : LowerSet α`). -/
instance instOrderTop : OrderTop (ClosedLowerSet op) where
  top := ⟨⊤, LowerSet.isOpClosed_top op⟩
  le_top _ _ _ := LowerSet.mem_top

/-- Underlying lower set of `⊤ : ClosedLowerSet op` is `⊤ : LowerSet α`. -/
@[simp, grind =] lemma toLowerSet_top : ((⊤ : ClosedLowerSet op).toLowerSet) = ⊤ := rfl

/-- Every element belongs to `⊤ : ClosedLowerSet op`. -/
@[simp] lemma mem_top (x : α) : x ∈ (⊤ : ClosedLowerSet op) := LowerSet.mem_top

/-- Least element `⊥` in `ClosedLowerSet op` (the empty lower set `⊥ : LowerSet α`). -/
instance instOrderBot : OrderBot (ClosedLowerSet op) where
  bot := ⟨⊥, LowerSet.isOpClosed_bot op⟩
  bot_le _ _ hx := False.elim (LowerSet.notMem_bot hx)

/-- Underlying lower set of `⊥ : ClosedLowerSet op` is `⊥ : LowerSet α`. -/
@[simp, grind =] lemma toLowerSet_bot : ((⊥ : ClosedLowerSet op).toLowerSet) = ⊥ := rfl

/-- No element belongs to `⊥ : ClosedLowerSet op`. -/
@[simp] lemma notMem_bot (x : α) : x ∉ (⊥ : ClosedLowerSet op) :=
  @LowerSet.notMem_bot α _ x

/-- Binary meet semilattice structure on `ClosedLowerSet op` given by intersection. -/
instance instSemilatticeInf : SemilatticeInf (ClosedLowerSet op) where
  inf F G := ⟨F.toLowerSet ⊓ G.toLowerSet, F.op_closed.inf G.op_closed⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

/-- Underlying lower set of `F ⊓ G` is `F.toLowerSet ⊓ G.toLowerSet`. -/
@[simp, grind =] lemma toLowerSet_inf (F G : ClosedLowerSet op) :
    (F ⊓ G).toLowerSet = F.toLowerSet ⊓ G.toLowerSet := rfl

/-- Membership characterization for `F ⊓ G` in `ClosedLowerSet op`. -/
@[simp, grind =] lemma mem_inf_iff {F G : ClosedLowerSet op} {x : α} :
    x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl

/-- Arbitrary meet (`InfSet`) on `ClosedLowerSet op` given by intersection. -/
instance instInfSet : InfSet (ClosedLowerSet op) where
  sInf S := ⟨⨅ F ∈ S, F.toLowerSet,
    LowerSet.isOpClosed_iInf fun F ↦ LowerSet.isOpClosed_iInf fun _ ↦ F.op_closed⟩

/-- Underlying lower set of `sInf S` in `ClosedLowerSet op`. -/
@[simp, grind =] lemma toLowerSet_sInf (S : Set (ClosedLowerSet op)) :
    (sInf S).toLowerSet = ⨅ F ∈ S, F.toLowerSet := rfl

/-- Membership characterization for `sInf S` in `ClosedLowerSet op`. -/
@[grind =] lemma mem_sInf_iff {S : Set (ClosedLowerSet op)} {x : α} :
    x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := by
  change x ∈ ⨅ F ∈ S, F.toLowerSet ↔ ∀ F ∈ S, x ∈ F
  simp [LowerSet.mem_iInf_iff]

/-- `ClosedLowerSet op` is a `CompleteSemilatticeInf`. -/
instance instCompleteSemilatticeInf : CompleteSemilatticeInf (ClosedLowerSet op) where
  isGLB_sInf _ :=
    ⟨fun F hF _ hx ↦ (mem_sInf_iff.mp hx) F hF,
     fun _ hG _ hx ↦ mem_sInf_iff.mpr fun _ hF ↦ hG hF hx⟩

end BasicCarrier

end ClosedLowerSet

/-! ### Inductive Binary $+$-Trees and Closure Operator -/

/-- Finite nonempty binary `op`-trees over a lower set `F : LowerSet α`. -/
inductive OpTree {α : Type*} [PartialOrder α] (F : LowerSet α) : Type _ where
  /-- Leaf labeled by an element `x ∈ F`. -/
  | leaf (x : α) (hx : x ∈ F) : OpTree F
  /-- Internal binary node combining two subtrees. -/
  | node (l r : OpTree F) : OpTree F

namespace OpTree

variable {α : Type*} [PartialOrder α]

/-- Recursive evaluation `σ(t)` of a binary tree `t : OpTree F` with respect to `op`. -/
@[expose]
def eval (op : α → α → α) {F : LowerSet α} : OpTree F → α
  | leaf x _ => x
  | node l r => op (eval op l) (eval op r)

/-- Evaluation of a leaf tree `OpTree.leaf x hx` is `x`. -/
@[simp, grind =] lemma eval_leaf (op : α → α → α) {F : LowerSet α} {x : α} (hx : x ∈ F) :
    (leaf x hx).eval op = x := rfl

/-- Evaluation of a node `OpTree.node l r` is `op (l.eval op) (r.eval op)`. -/
@[simp, grind =] lemma eval_node (op : α → α → α) {F : LowerSet α} (l r : OpTree F) :
    (node l r).eval op = op (l.eval op) (r.eval op) := rfl

/-- Functorial transport of `OpTree` along an inclusion `F ≤ G` of lower sets. -/
@[expose]
def map {F G : LowerSet α} (h : F ≤ G) : OpTree F → OpTree G
  | leaf x hx => leaf x (h hx)
  | node l r => node (map h l) (map h r)

/-- Transport along `F ≤ G` preserves tree evaluation identically. -/
@[simp, grind =] lemma eval_map (op : α → α → α) {F G : LowerSet α} (h : F ≤ G)
    (t : OpTree F) : (t.map h).eval op = t.eval op := by
  induction t with
  | leaf _ _ => rfl
  | node l r ihl ihr => simp [map, ihl, ihr]

/-- Structural induction on `t : OpTree F` shows `t.eval op ∈ G` whenever `G` is `op`-closed and
contains `F`. -/
lemma eval_mem_of_isOpClosed {op : α → α → α} {F G : LowerSet α}
    (hFG : F ≤ G) (hG : LowerSet.IsOpClosed op G) (t : OpTree F) : t.eval op ∈ G := by
  induction t with
  | leaf x hx => exact hFG hx
  | node l r ihl ihr => exact hG ihl ihr

end OpTree

namespace ClosedLowerSet

section ClosureAdjunction

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- Inductive `+`-tree closure operator `α : LowerSet α → ClosedLowerSet op` sending a lower set
`F` to `{z | ∃ t : OpTree F, z ≤ t.eval op}`. -/
@[expose]
def alpha (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (F : LowerSet α) :
    ClosedLowerSet op where
  toLowerSet :=
    { carrier := {z : α | ∃ t : OpTree F, z ≤ t.eval op}
      lower' := fun _ _ hba ⟨t, hle⟩ ↦ ⟨t, hba.trans hle⟩ }
  op_closed' _ _ := by
    rintro ⟨t₁, hx⟩ ⟨t₂, hy⟩
    exact ⟨OpTree.node t₁ t₂, hop hx hy⟩

/-- Definitional presentation of `ClosedLowerSet.alpha`. -/
lemma alpha_def (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (F : LowerSet α) :
    alpha hop F =
      ⟨⟨{z : α | ∃ t : OpTree F, z ≤ t.eval op},
        fun _ _ hba ⟨t, hle⟩ ↦ ⟨t, hba.trans hle⟩⟩,
        fun _ _ ⟨t₁, hx⟩ ⟨t₂, hy⟩ ↦ ⟨OpTree.node t₁ t₂, hop hx hy⟩⟩ := rfl

/-- Membership characterization for `ClosedLowerSet.alpha hop F`. -/
@[grind =] lemma mem_alpha_iff
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) {F : LowerSet α} {z : α} :
    z ∈ alpha hop F ↔ ∃ t : OpTree F, z ≤ t.eval op := Iff.rfl

/-- Underlying carrier set of `ClosedLowerSet.alpha hop F`. -/
@[simp, grind =] lemma coe_alpha
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (F : LowerSet α) :
    (alpha hop F : Set α) = {z : α | ∃ t : OpTree F, z ≤ t.eval op} := rfl

/-- Evaluation of any `OpTree F` belongs to `alpha hop F`. -/
lemma eval_mem_alpha (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {F : LowerSet α} (t : OpTree F) : t.eval op ∈ alpha hop F :=
  ⟨t, le_rfl⟩

/-- Monotonicity of `ClosedLowerSet.alpha`. -/
lemma alpha_mono (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    Monotone (alpha hop) := by
  intro F G hFG z ⟨t, hle⟩
  exact ⟨t.map hFG, by simpa using hle⟩

/-- Extensivity: `F ≤ (alpha hop F).toLowerSet` for all `F : LowerSet α`. -/
lemma le_forget_alpha (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F : LowerSet α) : F ≤ forget op (alpha hop F) :=
  fun x hx ↦ ⟨OpTree.leaf x hx, le_rfl⟩

/-- Retraction: `alpha hop (forget op G) = G` for every `op`-closed lower set `G`. -/
@[grind =] lemma alpha_forget
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (G : ClosedLowerSet op) :
    alpha hop (forget op G) = G := by
  refine ClosedLowerSet.ext (SetLike.ext fun z ↦ ?_)
  constructor
  · rintro ⟨t, hle⟩
    exact G.lower hle (OpTree.eval_mem_of_isOpClosed le_rfl G.op_closed t)
  · intro hz
    exact le_forget_alpha hop (forget op G) hz

/-- Retraction in simp-normal form: `alpha hop G.toLowerSet = G`. -/
@[simp, grind =] lemma alpha_toLowerSet
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (G : ClosedLowerSet op) :
    alpha hop G.toLowerSet = G :=
  alpha_forget hop G

/-- Galois connection adjunction `alpha hop ⊣ forget op`. -/
theorem alpha_le_iff (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {F : LowerSet α} {G : ClosedLowerSet op} :
    alpha hop F ≤ G ↔ F ≤ forget op G :=
  ⟨fun h ↦ (le_forget_alpha hop F).trans h,
   fun h ↦ (alpha_mono hop h).trans_eq (alpha_forget hop G)⟩

/-- `ClosedLowerSet.alpha hop` packaged as a monotone map `LowerSet α →o ClosedLowerSet op`. -/
@[expose]
def alphaOrderHom (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    LowerSet α →o ClosedLowerSet op where
  toFun := alpha hop
  monotone' := alpha_mono hop

/-- Evaluation of `ClosedLowerSet.alphaOrderHom`. -/
@[simp, grind =] lemma alphaOrderHom_apply
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (F : LowerSet α) :
    alphaOrderHom hop F = alpha hop F := rfl

/-- Galois insertion between `alpha hop` and `forget op`. -/
@[expose]
def galoisInsertionAlphaForget
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    GaloisInsertion (alpha hop) (forget op) :=
  GaloisInsertion.monotoneIntro (forget op).monotone (alpha_mono hop)
    (le_forget_alpha hop) (alpha_forget hop)

/-- The Galois insertion `galoisInsertionAlphaForget` induces the closure operator
`F ↦ (alpha hop F).toLowerSet` on `LowerSet α`. -/
@[expose]
def opClosure (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    ClosureOperator (LowerSet α) where
  toFun F := (alpha hop F).toLowerSet
  monotone' _ _ h := alpha_mono hop h
  le_closure' := le_forget_alpha hop
  idempotent' F := congrArg (forget op) (alpha_forget hop (alpha hop F))
  IsClosed F := LowerSet.IsOpClosed op F
  isClosed_iff {F} := by
    constructor
    · intro hF
      exact congrArg (forget op) (alpha_forget hop ⟨F, hF⟩)
    · intro hF
      rw [← hF]
      exact (alpha hop F).op_closed

/-- Evaluation of `ClosedLowerSet.opClosure hop` at `F : LowerSet α`. -/
@[simp, grind =] lemma opClosure_apply
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (F : LowerSet α) :
    opClosure hop F = (alpha hop F).toLowerSet := rfl

/-- Closed elements of `opClosure hop` coincide with `LowerSet.IsOpClosed op`. -/
@[simp, grind =] lemma opClosure_isClosed_iff
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (F : LowerSet α) :
    (opClosure hop).IsClosed F ↔ LowerSet.IsOpClosed op F := Iff.rfl

/-- `alpha hop ⊥ = ⊥` since `⊥ : LowerSet α` is already `op`-closed. -/
@[simp, grind =] lemma alpha_bot
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    alpha hop (⊥ : LowerSet α) = ⊥ :=
  alpha_forget hop ⊥

/-- `alpha hop ⊤ = ⊤` since `⊤ : LowerSet α` is already `op`-closed. -/
@[simp, grind =] lemma alpha_top
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    alpha hop (⊤ : LowerSet α) = ⊤ :=
  alpha_forget hop ⊤

end ClosureAdjunction

/-! ### Complete Lattice Structure -/

section CompleteLatticeStructure

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- Binary join on `ClosedLowerSet op` defined by `alpha hop (F.toLowerSet ⊔ G.toLowerSet)`. -/
@[expose]
protected def sup (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F G : ClosedLowerSet op) : ClosedLowerSet op :=
  alpha hop (F.toLowerSet ⊔ G.toLowerSet)

/-- Indexed/set supremum on `ClosedLowerSet op` defined by
`alpha hop (⨆ F ∈ S, F.toLowerSet)`. -/
@[expose]
protected def sSup (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (S : Set (ClosedLowerSet op)) : ClosedLowerSet op :=
  alpha hop (⨆ F ∈ S, F.toLowerSet)

/-- Definitional presentation of `ClosedLowerSet.sup`. -/
lemma sup_def (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F G : ClosedLowerSet op) :
    ClosedLowerSet.sup hop F G = alpha hop (F.toLowerSet ⊔ G.toLowerSet) := rfl

/-- Definitional presentation of `ClosedLowerSet.sSup`. -/
lemma sSup_def (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (S : Set (ClosedLowerSet op)) :
    ClosedLowerSet.sSup hop S = alpha hop (⨆ F ∈ S, F.toLowerSet) := rfl

/-- Universal property of binary join `ClosedLowerSet.sup`. -/
@[simp, grind =] protected lemma sup_le_iff
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {F G H : ClosedLowerSet op} :
    ClosedLowerSet.sup hop F G ≤ H ↔ F ≤ H ∧ G ≤ H := by
  rw [sup_def, alpha_le_iff]
  exact _root_.sup_le_iff

/-- Left injection into `ClosedLowerSet.sup`. -/
protected lemma le_sup_left (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F G : ClosedLowerSet op) : F ≤ ClosedLowerSet.sup hop F G :=
  ((ClosedLowerSet.sup_le_iff hop (F := F) (G := G)
    (H := ClosedLowerSet.sup hop F G)).mp le_rfl).1

/-- Right injection into `ClosedLowerSet.sup`. -/
protected lemma le_sup_right (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F G : ClosedLowerSet op) : G ≤ ClosedLowerSet.sup hop F G :=
  ((ClosedLowerSet.sup_le_iff hop (F := F) (G := G)
    (H := ClosedLowerSet.sup hop F G)).mp le_rfl).2

/-- Introduction rule for `ClosedLowerSet.sup hop F G ≤ H`. -/
protected lemma sup_le (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {F G H : ClosedLowerSet op} (h₁ : F ≤ H) (h₂ : G ≤ H) :
    ClosedLowerSet.sup hop F G ≤ H :=
  (ClosedLowerSet.sup_le_iff hop).mpr ⟨h₁, h₂⟩

/-- Universal property of arbitrary join `ClosedLowerSet.sSup`. -/
@[grind =] protected lemma sSup_le_iff
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {S : Set (ClosedLowerSet op)} {H : ClosedLowerSet op} :
    ClosedLowerSet.sSup hop S ≤ H ↔ ∀ F ∈ S, F ≤ H := by
  rw [sSup_def, alpha_le_iff]
  simp only [forget_apply, iSup_le_iff]
  rfl

/-- `alpha` preserves binary joins. -/
@[simp, grind =] lemma alpha_sup (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F G : LowerSet α) :
    alpha hop (F ⊔ G) = ClosedLowerSet.sup hop (alpha hop F) (alpha hop G) := by
  refine le_antisymm ?_ ?_
  · rw [alpha_le_iff]
    exact _root_.sup_le ((le_forget_alpha hop F).trans (ClosedLowerSet.le_sup_left hop _ _))
      ((le_forget_alpha hop G).trans (ClosedLowerSet.le_sup_right hop _ _))
  · rw [ClosedLowerSet.sup_le_iff]
    exact ⟨alpha_mono hop _root_.le_sup_left, alpha_mono hop _root_.le_sup_right⟩

/-- `alpha` preserves arbitrary joins (`sSup`). -/
lemma alpha_sSup (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (S : Set (LowerSet α)) :
    alpha hop (SupSet.sSup S) = ClosedLowerSet.sSup hop (alpha hop '' S) := by
  refine le_antisymm ?_ ?_
  · rw [alpha_le_iff, sSup_eq_iSup]
    refine iSup₂_le fun F hF ↦ ?_
    refine (le_forget_alpha hop F).trans ?_
    have hmem : alpha hop F ∈ alpha hop '' S := ⟨F, hF, rfl⟩
    exact (ClosedLowerSet.sSup_le_iff hop).mp le_rfl _ hmem
  · rw [ClosedLowerSet.sSup_le_iff]
    rintro _ ⟨F, hF, rfl⟩
    exact alpha_mono hop (le_sSup hF)

/-- Complete lattice structure on `ClosedLowerSet op` induced by a bimonotone operation `op`. -/
@[expose, instance_reducible]
def completeLattice (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    CompleteLattice (ClosedLowerSet op) where
  toPartialOrder := instPartialOrder
  inf := (· ⊓ ·)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⊤
  le_top _ := le_top
  bot := ⊥
  bot_le _ := bot_le
  sInf := InfSet.sInf
  isGLB_sInf _ := instCompleteSemilatticeInf.isGLB_sInf _
  sup := ClosedLowerSet.sup hop
  le_sup_left := ClosedLowerSet.le_sup_left hop
  le_sup_right := ClosedLowerSet.le_sup_right hop
  sup_le _ _ _ h₁ h₂ := ClosedLowerSet.sup_le hop h₁ h₂
  sSup := ClosedLowerSet.sSup hop
  isLUB_sSup _ :=
    ⟨fun F hF ↦ (ClosedLowerSet.sSup_le_iff hop).mp le_rfl F hF,
     fun _ hH ↦ (ClosedLowerSet.sSup_le_iff hop).mpr hH⟩

/-- Binary join in `ClosedLowerSet.completeLattice hop` coincides with `ClosedLowerSet.sup hop`. -/
@[simp, grind =] lemma completeLattice_sup
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F G : ClosedLowerSet op) :
    @Max.max (ClosedLowerSet op) (completeLattice hop).toMax F G =
      ClosedLowerSet.sup hop F G := rfl

/-- Arbitrary join in `ClosedLowerSet.completeLattice hop` coincides with
`ClosedLowerSet.sSup hop`. -/
@[simp, grind =] lemma completeLattice_sSup
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (S : Set (ClosedLowerSet op)) :
    @SupSet.sSup (ClosedLowerSet op) (completeLattice hop).toSupSet S =
      ClosedLowerSet.sSup hop S := rfl

end CompleteLatticeStructure

/-! ### Principal $+$-Closed Embedding $\eta^+$ -/

section PrincipalClosedEmbedding

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- Principal $+$-closed lower-set map `η⁺ : α → ClosedLowerSet op`, defined by
`eta hop x = alpha hop (LowerSet.Iic x)`. -/
@[expose]
def eta (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (x : α) :
    ClosedLowerSet op :=
  alpha hop (LowerSet.Iic x)

/-- Definitional presentation of `ClosedLowerSet.eta`. -/
lemma eta_def (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (x : α) :
    eta hop x = alpha hop (LowerSet.Iic x) := rfl

/-- Every element `x` belongs to `eta hop x`. -/
@[simp] lemma self_mem_eta (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (x : α) :
    x ∈ eta hop x :=
  le_forget_alpha hop (LowerSet.Iic x) (LowerSet.mem_Iic_iff.mpr le_rfl)

/-- Lower set `LowerSet.Iic x` is contained in `forget op (eta hop x)`. -/
lemma iic_le_forget_eta (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (x : α) :
    LowerSet.Iic x ≤ forget op (eta hop x) :=
  le_forget_alpha hop (LowerSet.Iic x)

/-- Universal property of `eta`: `eta hop x ≤ G ↔ x ∈ G`. -/
@[simp, grind =] lemma eta_le_iff
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {x : α} {G : ClosedLowerSet op} :
    eta hop x ≤ G ↔ x ∈ G := by
  rw [eta_def, alpha_le_iff, forget_apply, LowerSet.Iic_le]
  rfl

/-- Monotonicity of `ClosedLowerSet.eta`. -/
lemma eta_mono (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    Monotone (eta hop) :=
  fun _ _ hxy ↦ alpha_mono hop (LowerSet.iicOrderEmbedding α |>.monotone hxy)

/-- `ClosedLowerSet.eta` packaged as a monotone map `α →o ClosedLowerSet op`. -/
@[expose]
def etaOrderHom (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    α →o ClosedLowerSet op where
  toFun := eta hop
  monotone' := eta_mono hop

/-- Evaluation of `ClosedLowerSet.etaOrderHom`. -/
@[simp, grind =] lemma etaOrderHom_apply
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d) (x : α) :
    etaOrderHom hop x = eta hop x := rfl

/-- Subadditivity of `eta`: `eta hop (op x y) ≤ ClosedLowerSet.sup hop (eta hop x) (eta hop y)`. -/
theorem eta_op_le_sup (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (x y : α) :
    eta hop (op x y) ≤ ClosedLowerSet.sup hop (eta hop x) (eta hop y) := by
  rw [eta_le_iff]
  exact op_mem
    ((ClosedLowerSet.le_sup_left hop (eta hop x) (eta hop y)) (self_mem_eta hop x))
    ((ClosedLowerSet.le_sup_right hop (eta hop x) (eta hop y)) (self_mem_eta hop y))

/-- When `op x x ≤ x`, `LowerSet.Iic x` is already `op`-closed and equals
`(eta hop x).toLowerSet`. -/
theorem toLowerSet_eta_of_op_self_le
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {x : α} (hxx : op x x ≤ x) :
    (eta hop x).toLowerSet = LowerSet.Iic x := by
  let G : ClosedLowerSet op := ⟨LowerSet.Iic x, LowerSet.isOpClosed_iic_of_op_self_le hop hxx⟩
  change forget op (alpha hop (forget op G)) = LowerSet.Iic x
  rw [alpha_forget]
  rfl

/-- Constructor equality `eta hop x = ⟨LowerSet.Iic x, ...⟩` whenever `op x x ≤ x`. -/
theorem eta_of_op_self_le
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {x : α} (hxx : op x x ≤ x) :
    eta hop x = ⟨LowerSet.Iic x, LowerSet.isOpClosed_iic_of_op_self_le hop hxx⟩ :=
  toLowerSet_injective (toLowerSet_eta_of_op_self_le hop hxx)

/-- When `op x x ≤ x`, membership in `eta hop x` reduces to `z ≤ x`. -/
lemma mem_eta_iff_of_op_self_le
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {x : α} (hxx : op x x ≤ x) (z : α) :
    z ∈ eta hop x ↔ z ≤ x := by
  rw [← mem_toLowerSet, toLowerSet_eta_of_op_self_le hop hxx, LowerSet.mem_Iic_iff]

end PrincipalClosedEmbedding

end ClosedLowerSet

/-! ### Inductive Tree Multiplication and Distributive Day Lifting -/

namespace OpTree

section TreeMultiplication

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- Right multiplication of a `+`-tree `c : OpTree F` by an element `y ∈ G`, producing a tree
over `M.dayMul F G`. -/
@[expose]
def mulRight (M : Pomonoid α) {F G : LowerSet α} :
    OpTree F → ∀ {y : α}, y ∈ G → OpTree (M.dayMul F G)
  | leaf x hx, y, hy => leaf (M.mul x y) (M.mul_mem_dayMul hx hy)
  | node l r, _, hy => node (mulRight M l hy) (mulRight M r hy)

/-- Distributivity upper bound for right tree multiplication:
`M.mul (c.eval op) y ≤ (c.mulRight M hy).eval op`. -/
lemma mul_eval_le_eval_mulRight
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α) (hdistrib : ∀ x y z : α, M.mul (op x y) z ≤ op (M.mul x z) (M.mul y z))
    {F G : LowerSet α} (c : OpTree F) {y : α} (hy : y ∈ G) :
    M.mul (c.eval op) y ≤ (c.mulRight M hy).eval op := by
  induction c with
  | leaf x hx => exact le_rfl
  | node l r ihl ihr =>
    calc
      M.mul ((node l r).eval op) y
          = M.mul (op (l.eval op) (r.eval op)) y := rfl
      _ ≤ op (M.mul (l.eval op) y) (M.mul (r.eval op) y) := hdistrib _ _ y
      _ ≤ op ((l.mulRight M hy).eval op) ((r.mulRight M hy).eval op) := hop ihl ihr
      _ = ((node l r).mulRight M hy).eval op := rfl

/-- Binary tree multiplication `c •^t d` combining `c : OpTree F` and `d : OpTree G` into a
tree over `C.toPomonoid.dayMul F G`. -/
@[expose]
def mul (C : CommPomonoid α) {F G : LowerSet α} (c : OpTree F) :
    OpTree G → OpTree (C.toPomonoid.dayMul F G)
  | leaf _ hy => c.mulRight C.toPomonoid hy
  | node l r => node (mul C c l) (mul C c r)

/-- Distributivity upper bound for tree multiplication:
`C.mul (c.eval op) (d.eval op) ≤ (c.mul C d).eval op`. -/
lemma mul_eval_le_eval_mul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    {F G : LowerSet α} (c : OpTree F) (d : OpTree G) :
    C.mul (c.eval op) (d.eval op) ≤ (c.mul C d).eval op := by
  induction d with
  | leaf y hy => exact c.mul_eval_le_eval_mulRight hop C.toPomonoid hdistrib hy
  | node l r ihl ihr =>
    calc
      C.mul (c.eval op) ((node l r).eval op)
          = C.mul (op (l.eval op) (r.eval op)) (c.eval op) := C.mul_comm _ _
      _ ≤ op (C.mul (l.eval op) (c.eval op)) (C.mul (r.eval op) (c.eval op)) := hdistrib _ _ _
      _ = op (C.mul (c.eval op) (l.eval op)) (C.mul (c.eval op) (r.eval op)) := by
        rw [C.mul_comm (c.eval op) (l.eval op), C.mul_comm (c.eval op) (r.eval op)]
      _ ≤ op ((c.mul C l).eval op) ((c.mul C r).eval op) := hop ihl ihr
      _ = (c.mul C (node l r)).eval op := rfl

end TreeMultiplication

end OpTree

namespace ClosedLowerSet

section DistributiveDayLifting

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- Lifted Day product on `ClosedLowerSet op` for a distributive commutative pomonoid `C`:
`ClosedLowerSet.dayMul hop C F G = alpha hop (C.toPomonoid.dayMul F.toLowerSet G.toLowerSet)`. -/
@[expose]
def dayMul (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α) (F G : ClosedLowerSet op) : ClosedLowerSet op :=
  alpha hop (C.toPomonoid.dayMul F.toLowerSet G.toLowerSet)

/-- Definitional presentation of `ClosedLowerSet.dayMul`. -/
lemma dayMul_def (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α) (F G : ClosedLowerSet op) :
    dayMul hop C F G = alpha hop (C.toPomonoid.dayMul F.toLowerSet G.toLowerSet) := rfl

/-- Lifted Day unit on `ClosedLowerSet op` for a distributive commutative pomonoid `C`:
`ClosedLowerSet.dayOne hop C = alpha hop C.toPomonoid.dayOne`. -/
@[expose]
def dayOne (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α) : ClosedLowerSet op :=
  alpha hop C.toPomonoid.dayOne

/-- Definitional presentation of `ClosedLowerSet.dayOne`. -/
lemma dayOne_def (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α) :
    dayOne hop C = alpha hop C.toPomonoid.dayOne := rfl

/-- Under distributivity over `op`, the Day residual `C.dayHimp F.toLowerSet G.toLowerSet` of
`op`-closed lower sets is already `op`-closed. -/
lemma isOpClosed_dayHimp (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G : ClosedLowerSet op) :
    LowerSet.IsOpClosed op (C.dayHimp F.toLowerSet G.toLowerSet) := by
  intro z₁ z₂ hz₁ hz₂
  rw [CommPomonoid.mem_dayHimp] at hz₁ hz₂ ⊢
  intro x hx
  have h1 : C.mul x z₁ ∈ G := hz₁ x hx
  have h2 : C.mul x z₂ ∈ G := hz₂ x hx
  have hle : C.mul x (op z₁ z₂) ≤ op (C.mul x z₁) (C.mul x z₂) := by
    rw [C.mul_comm x (op z₁ z₂), C.mul_comm x z₁, C.mul_comm x z₂]
    exact hdistrib z₁ z₂ x
  exact G.lower hle (G.op_closed h1 h2)

/-- Lifted Day residual on `ClosedLowerSet op` for a distributive commutative pomonoid `C`. -/
@[expose]
def dayHimp (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G : ClosedLowerSet op) : ClosedLowerSet op where
  toLowerSet := C.dayHimp F.toLowerSet G.toLowerSet
  op_closed' := isOpClosed_dayHimp C hdistrib F G

/-- Underlying lower set of `ClosedLowerSet.dayHimp`. -/
@[simp, grind =] lemma toLowerSet_dayHimp (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G : ClosedLowerSet op) :
    (dayHimp C hdistrib F G).toLowerSet = C.dayHimp F.toLowerSet G.toLowerSet := rfl

/-- Membership criterion for `ClosedLowerSet.dayHimp`. -/
@[simp, grind =] lemma mem_dayHimp {C : CommPomonoid α}
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    {F G : ClosedLowerSet op} {z : α} :
    z ∈ dayHimp C hdistrib F G ↔ ∀ x ∈ F, C.mul x z ∈ G := Iff.rfl

/-- Bimonotonicity of `ClosedLowerSet.dayMul`. -/
lemma dayMul_mono (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α) {F₁ F₂ G₁ G₂ : ClosedLowerSet op}
    (hF : F₁ ≤ F₂) (hG : G₁ ≤ G₂) :
    dayMul hop C F₁ G₁ ≤ dayMul hop C F₂ G₂ :=
  alpha_mono hop (C.toPomonoid.dayMul_mono hF hG)

/-- Commutativity of `ClosedLowerSet.dayMul`. -/
theorem dayMul_comm (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α) (F G : ClosedLowerSet op) :
    dayMul hop C F G = dayMul hop C G F := by
  rw [dayMul_def, C.dayMul_comm, ← dayMul_def]

/-- Key closure-preservation theorem for distributive Day multiplication:
`dayMul hop C (alpha hop F) (alpha hop G) = alpha hop (C.toPomonoid.dayMul F G)`. -/
theorem alpha_dayMul_alpha
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G : LowerSet α) :
    dayMul hop C (alpha hop F) (alpha hop G) = alpha hop (C.toPomonoid.dayMul F G) := by
  refine le_antisymm ?_ ?_
  · rw [dayMul_def, alpha_le_iff]
    intro z hz
    rw [SetLike.mem_coe, Pomonoid.mem_dayMul] at hz
    obtain ⟨a, ha, b, hb, hzab⟩ := hz
    rw [mem_toLowerSet, mem_alpha_iff] at ha hb
    obtain ⟨c, hac⟩ := ha
    obtain ⟨d, hbd⟩ := hb
    exact ⟨c.mul C d, hzab.trans ((C.mul_le_mul hac hbd).trans
      (OpTree.mul_eval_le_eval_mul hop C hdistrib c d))⟩
  · exact alpha_mono hop
      (C.toPomonoid.dayMul_mono (le_forget_alpha hop F) (le_forget_alpha hop G))

/-- Left-partial closure-absorption identity for `dayMul`. -/
theorem dayMul_alpha_left
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F : LowerSet α) (G : ClosedLowerSet op) :
    dayMul hop C (alpha hop F) G = alpha hop (C.toPomonoid.dayMul F G.toLowerSet) := by
  conv_lhs => rw [← alpha_forget hop G, forget_apply]
  exact alpha_dayMul_alpha hop C hdistrib F G.toLowerSet

/-- Right-partial closure-absorption identity for `dayMul`. -/
theorem dayMul_alpha_right
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F : ClosedLowerSet op) (G : LowerSet α) :
    dayMul hop C F (alpha hop G) = alpha hop (C.toPomonoid.dayMul F.toLowerSet G) := by
  conv_lhs => rw [← alpha_forget hop F, forget_apply]
  exact alpha_dayMul_alpha hop C hdistrib F.toLowerSet G

/-- Associativity of `ClosedLowerSet.dayMul`. -/
theorem dayMul_assoc
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G H : ClosedLowerSet op) :
    dayMul hop C (dayMul hop C F G) H = dayMul hop C F (dayMul hop C G H) := by
  rw [dayMul_def hop C F G, dayMul_alpha_left hop C hdistrib,
    dayMul_def hop C G H, dayMul_alpha_right hop C hdistrib,
    C.toPomonoid.dayMul_assoc]

/-- Left unit law for `ClosedLowerSet.dayMul`. -/
@[simp, grind =] theorem dayMul_one_left
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F : ClosedLowerSet op) :
    dayMul hop C (dayOne hop C) F = F := by
  rw [dayOne_def, dayMul_alpha_left hop C hdistrib, C.toPomonoid.dayMul_one_left,
    ← forget_apply, alpha_forget]

/-- Right unit law for `ClosedLowerSet.dayMul`. -/
@[simp, grind =] theorem dayMul_one_right
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F : ClosedLowerSet op) :
    dayMul hop C F (dayOne hop C) = F := by
  rw [dayMul_comm, dayMul_one_left hop C hdistrib]

/-- Fundamental residuation equivalence for `ClosedLowerSet.dayMul` and
`ClosedLowerSet.dayHimp`. -/
theorem dayMul_le_iff_le_dayHimp
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (H F G : ClosedLowerSet op) :
    dayMul hop C H F ≤ G ↔ H ≤ dayHimp C hdistrib F G := by
  rw [dayMul_def, alpha_le_iff, forget_apply, C.dayMul_le_iff_le_dayHimp]
  rfl

/-- Lifted commutative pomonoid structure on `ClosedLowerSet op` induced by a distributive
commutative pomonoid `C`. -/
@[expose]
def distribDay
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z)) :
    CommPomonoid (ClosedLowerSet op) where
  mul := dayMul hop C
  one := dayOne hop C
  mul_assoc' := dayMul_assoc hop C hdistrib
  one_mul' := dayMul_one_left hop C hdistrib
  mul_one' := dayMul_one_right hop C hdistrib
  mul_le_mul' h₁ h₂ := dayMul_mono hop C h₁ h₂
  mul_comm' := dayMul_comm hop C

/-- Lifted residuated commutative pomonoid structure on `ClosedLowerSet op` induced by a
distributive commutative pomonoid `C`. -/
@[expose]
def distribDayResiduated
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z)) :
    ResiduatedCommPomonoid (ClosedLowerSet op) where
  __ := distribDay hop C hdistrib
  himp := dayHimp C hdistrib
  mul_le_iff_le_himp' := dayMul_le_iff_le_dayHimp hop C hdistrib

/-- Underlying commutative pomonoid of `distribDayResiduated` is `distribDay`. -/
@[simp, grind =] lemma distribDayResiduated_toCommPomonoid
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z)) :
    (distribDayResiduated hop C hdistrib).toCommPomonoid = distribDay hop C hdistrib := rfl

/-- Multiplication in `distribDayResiduated` is `ClosedLowerSet.dayMul`. -/
@[grind =] lemma distribDayResiduated_mul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G : ClosedLowerSet op) :
    (distribDayResiduated hop C hdistrib).mul F G = dayMul hop C F G := rfl

/-- Unit in `distribDayResiduated` is `ClosedLowerSet.dayOne`. -/
@[grind =] lemma distribDayResiduated_one
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z)) :
    (distribDayResiduated hop C hdistrib).one = dayOne hop C := rfl

/-- Residual in `distribDayResiduated` is `ClosedLowerSet.dayHimp`. -/
@[simp, grind =] lemma distribDayResiduated_himp
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G : ClosedLowerSet op) :
    (distribDayResiduated hop C hdistrib).himp F G = dayHimp C hdistrib F G := rfl

/-- Strict monoidality of `eta` for distributive Day multiplication:
`eta hop (C.mul x y) = (distribDayResiduated hop C hdistrib).mul (eta hop x) (eta hop y)`. -/
theorem eta_distribDay_mul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (x y : α) :
    eta hop (C.mul x y) =
      (distribDayResiduated hop C hdistrib).mul (eta hop x) (eta hop y) := by
  simp only [distribDayResiduated_mul, eta_def]
  rw [alpha_dayMul_alpha hop C hdistrib, C.toPomonoid.dayMul_iic]

/-- Strict monoidality of `eta` for the distributive Day unit:
`eta hop C.one = (distribDayResiduated hop C hdistrib).one`. -/
theorem eta_distribDay_one
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z)) :
    eta hop C.one = (distribDayResiduated hop C hdistrib).one := rfl

/-- Distributive Day multiplication distributes over arbitrary suprema in the left argument. -/
theorem dayMul_sSup_left
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (S : Set (ClosedLowerSet op)) (G : ClosedLowerSet op) :
    dayMul hop C (ClosedLowerSet.sSup hop S) G =
      ClosedLowerSet.sSup hop ((fun F ↦ dayMul hop C F G) '' S) := by
  refine le_antisymm ?_ ?_
  · rw [dayMul_le_iff_le_dayHimp hop C hdistrib, ClosedLowerSet.sSup_le_iff]
    intro F hF
    rw [← dayMul_le_iff_le_dayHimp hop C hdistrib]
    exact (ClosedLowerSet.sSup_le_iff hop).mp le_rfl _ ⟨F, hF, rfl⟩
  · rw [ClosedLowerSet.sSup_le_iff]
    rintro _ ⟨F, hF, rfl⟩
    exact dayMul_mono hop C ((ClosedLowerSet.sSup_le_iff hop).mp le_rfl F hF) le_rfl

/-- Distributive Day multiplication distributes over arbitrary suprema in the right argument. -/
theorem dayMul_sSup_right
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F : ClosedLowerSet op) (S : Set (ClosedLowerSet op)) :
    dayMul hop C F (ClosedLowerSet.sSup hop S) =
      ClosedLowerSet.sSup hop ((fun G ↦ dayMul hop C F G) '' S) := by
  simpa only [dayMul_comm hop C F] using dayMul_sSup_left hop C hdistrib S F

end DistributiveDayLifting

/-! ### Lifting Duoidal Pomonoids and Duoidal Preservation -/

section DuoidalDayLifting

variable {α : Type*} [PartialOrder α] {op : α → α → α}

/-- When `op` satisfies the interchange inequality over a pomonoid `M`, the Day convolution
product `M.dayMul F.toLowerSet G.toLowerSet` of `op`-closed lower sets is already `op`-closed. -/
lemma isOpClosed_dayMul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (F G : ClosedLowerSet op) :
    LowerSet.IsOpClosed op (M.dayMul F.toLowerSet G.toLowerSet) := by
  intro a b ha hb
  rw [Pomonoid.mem_dayMul] at ha hb ⊢
  obtain ⟨w, hw, x, hx, haw⟩ := ha
  obtain ⟨y, hy, z, hz, hby⟩ := hb
  refine ⟨op w y, F.op_closed hw hy, op x z, G.op_closed hx hz, ?_⟩
  exact (hop haw hby).trans (hduop w x y z)

/-- Lifted Day product on `ClosedLowerSet op` for a pomonoid `M` duoidal under `op`. -/
@[expose]
def duoidalDayMul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (F G : ClosedLowerSet op) : ClosedLowerSet op where
  toLowerSet := M.dayMul F.toLowerSet G.toLowerSet
  op_closed' := isOpClosed_dayMul hop M hduop F G

/-- Underlying lower set of `ClosedLowerSet.duoidalDayMul` is
`M.dayMul F.toLowerSet G.toLowerSet`. -/
@[simp, grind =] lemma toLowerSet_duoidalDayMul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (F G : ClosedLowerSet op) :
    (duoidalDayMul hop M hduop F G).toLowerSet = M.dayMul F.toLowerSet G.toLowerSet := rfl

/-- Membership criterion for `ClosedLowerSet.duoidalDayMul`. -/
@[simp, grind =] lemma mem_duoidalDayMul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    {F G : ClosedLowerSet op} {z : α} :
    z ∈ duoidalDayMul hop M hduop F G ↔ ∃ x ∈ F, ∃ y ∈ G, z ≤ M.mul x y := Iff.rfl

/-- Bimonotonicity of `ClosedLowerSet.duoidalDayMul`. -/
lemma duoidalDayMul_mono
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    {F₁ F₂ G₁ G₂ : ClosedLowerSet op} (hF : F₁ ≤ F₂) (hG : G₁ ≤ G₂) :
    duoidalDayMul hop M hduop F₁ G₁ ≤ duoidalDayMul hop M hduop F₂ G₂ :=
  M.dayMul_mono hF hG

/-- Submonoidality of `eta` for duoidal Day multiplication:
`eta hop (M.mul x y) ≤ duoidalDayMul hop M hduop (eta hop x) (eta hop y)`. -/
theorem eta_duoidalDay_mul_le
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (x y : α) :
    eta hop (M.mul x y) ≤ duoidalDayMul hop M hduop (eta hop x) (eta hop y) := by
  rw [eta_def, alpha_le_iff, forget_apply, toLowerSet_duoidalDayMul, ← M.dayMul_iic]
  exact M.dayMul_mono (iic_le_forget_eta hop x) (iic_le_forget_eta hop y)

/-- When `op M.one M.one ≤ M.one`, the Day unit `M.dayOne` is already `op`-closed. -/
lemma isOpClosed_dayOne
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α) (hj : op M.one M.one ≤ M.one) : LowerSet.IsOpClosed op M.dayOne :=
  LowerSet.isOpClosed_iic_of_op_self_le hop hj

/-- Lifted Day unit on `ClosedLowerSet op` for a pomonoid `M` satisfying
`op M.one M.one ≤ M.one`. -/
@[expose]
def duoidalDayOne
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α) (hj : op M.one M.one ≤ M.one) : ClosedLowerSet op where
  toLowerSet := M.dayOne
  op_closed' := isOpClosed_dayOne hop M hj

/-- Underlying lower set of `ClosedLowerSet.duoidalDayOne` is `M.dayOne`. -/
@[simp, grind =] lemma toLowerSet_duoidalDayOne
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α) (hj : op M.one M.one ≤ M.one) :
    (duoidalDayOne hop M hj).toLowerSet = M.dayOne := rfl

/-- Membership criterion for `ClosedLowerSet.duoidalDayOne`. -/
@[simp, grind =] lemma mem_duoidalDayOne
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α) (hj : op M.one M.one ≤ M.one) {z : α} :
    z ∈ duoidalDayOne hop M hj ↔ z ≤ M.one := Iff.rfl

/-- Lifted pomonoid structure `ClosedLowerSet.duoidalDay` on `ClosedLowerSet op` for a pomonoid
`M` duoidal under `op` with `op M.one M.one ≤ M.one`. -/
@[expose]
def duoidalDay
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (hj : op M.one M.one ≤ M.one) : Pomonoid (ClosedLowerSet op) where
  mul := duoidalDayMul hop M hduop
  one := duoidalDayOne hop M hj
  mul_assoc' _ _ _ := toLowerSet_injective (M.dayMul_assoc _ _ _)
  one_mul' _ := toLowerSet_injective (M.dayMul_one_left _)
  mul_one' _ := toLowerSet_injective (M.dayMul_one_right _)
  mul_le_mul' h₁ h₂ := duoidalDayMul_mono hop M hduop h₁ h₂

/-- Multiplication in `ClosedLowerSet.duoidalDay` is `ClosedLowerSet.duoidalDayMul`. -/
@[simp, grind =] lemma duoidalDay_mul
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (hj : op M.one M.one ≤ M.one) (F G : ClosedLowerSet op) :
    (duoidalDay hop M hduop hj).mul F G = duoidalDayMul hop M hduop F G := rfl

/-- Unit in `ClosedLowerSet.duoidalDay` is `ClosedLowerSet.duoidalDayOne`. -/
@[simp, grind =] lemma duoidalDay_one
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (hj : op M.one M.one ≤ M.one) :
    (duoidalDay hop M hduop hj).one = duoidalDayOne hop M hj := rfl

/-- Strict preservation of the unit by `eta` in the duoidal case:
`eta hop M.one = (duoidalDay hop M hduop hj).one`. -/
theorem eta_duoidalDay_one
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (M : Pomonoid α)
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (hj : op M.one M.one ≤ M.one) :
    eta hop M.one = (duoidalDay hop M hduop hj).one := by
  simpa [duoidalDay_one, duoidalDayOne, Pomonoid.dayOne_eq_iic] using eta_of_op_self_le hop hj

/-- When a distributive commutative pomonoid `C` and a duoidal pomonoid `M` share a unit
`C.one = M.one` with `op M.one M.one ≤ M.one`, their lifted units on `ClosedLowerSet op`
coincide. -/
lemma dayOne_eq_duoidalDayOne
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {C : CommPomonoid α} {M : Pomonoid α} (hone : C.one = M.one)
    (hj : op M.one M.one ≤ M.one) :
    dayOne hop C = duoidalDayOne hop M hj := by
  have h1 : C.toPomonoid.dayOne = M.dayOne := by
    rw [Pomonoid.dayOne_def, Pomonoid.dayOne_def, hone]
  rw [dayOne_def, h1, ← toLowerSet_duoidalDayOne hop M hj, ← forget_apply, alpha_forget]

/-- Duoidal preservation theorem: if `C` is duoidal over `M` on `α`, `C` distributes over `op`,
`op` interchanges over `M`, and `op M.one M.one ≤ M.one`, then `distribDayResiduated` is duoidal
over `duoidalDay` on `ClosedLowerSet op`. -/
theorem isDuoidal_distribDay_duoidalDay
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    {C : CommPomonoid α} {M : Pomonoid α}
    (hdu : IsDuoidal C.toPomonoid M)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z))
    (hj : op M.one M.one ≤ M.one) :
    IsDuoidal (distribDayResiduated hop C hdistrib).toPomonoid
      (duoidalDay hop M hduop hj) := by
  have hday : IsDuoidal C.toPomonoid.day M.day := IsDuoidal.day hdu
  refine ⟨fun W X Y Z ↦ ?_, ?_, ?_, ?_⟩
  · simp only [distribDayResiduated_toCommPomonoid, distribDay, dayMul_def,
      duoidalDay_mul, alpha_le_iff, forget_apply, toLowerSet_duoidalDayMul]
    exact (hday.interchange W.toLowerSet X.toLowerSet Y.toLowerSet Z.toLowerSet).trans
      (M.dayMul_mono (le_forget_alpha hop _) (le_forget_alpha hop _))
  · simp only [distribDayResiduated_toCommPomonoid, distribDay, dayMul_def,
      duoidalDay_one, toLowerSet_duoidalDayOne, alpha_le_iff, forget_apply]
    exact hday.one₂_mul_le
  · simp only [distribDayResiduated_toCommPomonoid, distribDay, dayOne_def,
      duoidalDay_mul, toLowerSet_duoidalDayMul, alpha_le_iff, forget_apply]
    exact hday.one₁_le_seq.trans (M.dayMul_mono (le_forget_alpha hop _) (le_forget_alpha hop _))
  · simp only [distribDayResiduated_toCommPomonoid, distribDay, dayOne_def,
      duoidalDay_one, toLowerSet_duoidalDayOne, alpha_le_iff, forget_apply]
    exact hday.one₁_le_one₂

end DuoidalDayLifting

end ClosedLowerSet

/-! ### Concrete Benchmark Models and Sharpness Witnesses -/

section ConcreteModels

namespace ClosedLowerSet

/-- Binary join distributivity in the left factor for `ClosedLowerSet.dayMul`. -/
theorem dayMul_sup_left {α : Type*} [PartialOrder α] {op : α → α → α}
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F₁ F₂ G : ClosedLowerSet op) :
    dayMul hop C (ClosedLowerSet.sup hop F₁ F₂) G =
      ClosedLowerSet.sup hop (dayMul hop C F₁ G) (dayMul hop C F₂ G) := by
  let _ := completeLattice hop
  exact (distribDayResiduated hop C hdistrib).sup_mul F₁ F₂ G

/-- Binary join distributivity in the right factor for `ClosedLowerSet.dayMul`. -/
theorem dayMul_sup_right {α : Type*} [PartialOrder α] {op : α → α → α}
    (hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (C : CommPomonoid α)
    (hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z))
    (F G₁ G₂ : ClosedLowerSet op) :
    dayMul hop C F (ClosedLowerSet.sup hop G₁ G₂) =
      ClosedLowerSet.sup hop (dayMul hop C F G₁) (dayMul hop C F G₂) := by
  let _ := completeLattice hop
  exact (distribDayResiduated hop C hdistrib).mul_sup F G₁ G₂

/-- On the non-linear poset `(Bool →o Bool) × (Bool →o Bool)` with `op = (· ⊔ ·)`:
1. `ClosedLowerSet op` is strictly smaller than `LowerSet _` (a binary union of principal
   lower sets fails `op`-closure);
2. both `C = CommPomonoid.ofSup _` and the non-commutative product composition pomonoid `M`
   lift to `ClosedLowerSet op` with `IsDuoidal` preserved, strictly ordered units, and
   non-commutative lifted `duoidalDay`. -/
private theorem orderHomProd_duoidal_lift_witness :
    let α := (Bool →o Bool) × (Bool →o Bool)
    let op : α → α → α := (· ⊔ ·)
    let hop : ∀ {a b c d : α}, a ≤ b → c ≤ d → op a c ≤ op b d :=
      fun hab hcd ↦ sup_le_sup hab hcd
    let C : CommPomonoid α := CommPomonoid.ofSup α
    let M : Pomonoid α := (Pomonoid.orderHomComp Bool).prod (Pomonoid.orderHomComp Bool)
    have hdistrib : ∀ x y z : α, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z) :=
      fun x y z ↦ by simp [C, op, sup_assoc]
    have hduop : ∀ w x y z : α, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z) :=
      IsDuoidal.sup_mul_interchange M
    have hj : op M.one M.one ≤ M.one := sup_le le_rfl le_rfl
    let D := distribDayResiduated hop C hdistrib
    let S := duoidalDay hop M hduop hj
    ¬ LowerSet.IsOpClosed op
        (LowerSet.Iic (OrderHom.const Bool false, OrderHom.const Bool true) ⊔
          LowerSet.Iic (OrderHom.const Bool true, OrderHom.const Bool false)) ∧
      IsDuoidal D.toPomonoid S ∧
      D.one < S.one ∧
      ¬ (∀ F G : ClosedLowerSet op, S.mul F G = S.mul G F) := by
  intro α op hop C M hdistrib hduop hj D S
  refine ⟨?_, isDuoidal_distribDay_duoidalDay hop (IsDuoidal.join_duoidal_seq M) hdistrib
    hduop hj, ?_, ?_⟩
  · intro hcl
    let a : α := (OrderHom.const Bool false, OrderHom.const Bool true)
    let b : α := (OrderHom.const Bool true, OrderHom.const Bool false)
    have ha : a ∈ LowerSet.Iic a ⊔ LowerSet.Iic b :=
      LowerSet.mem_sup_iff.mpr (Or.inl (LowerSet.mem_Iic_iff.mpr le_rfl))
    have hb : b ∈ LowerSet.Iic a ⊔ LowerSet.Iic b :=
      LowerSet.mem_sup_iff.mpr (Or.inr (LowerSet.mem_Iic_iff.mpr le_rfl))
    have hab := hcl ha hb
    rcases LowerSet.mem_sup_iff.mp hab with h1 | h2
    · exact absurd ((LowerSet.mem_Iic_iff.mp h1).1 false : (true : Bool) ≤ false) (by decide)
    · exact absurd ((LowerSet.mem_Iic_iff.mp h2).2 false : (true : Bool) ≤ false) (by decide)
  · rw [lt_iff_le_not_ge]
    refine ⟨(isDuoidal_distribDay_duoidalDay hop (IsDuoidal.join_duoidal_seq M) hdistrib
      hduop hj).one₁_le_one₂, ?_⟩
    intro hle
    have hmem : M.one ∈ D.one := hle ((mem_duoidalDayOne hop M hj).mpr le_rfl)
    have hc : op C.one C.one ≤ C.one := sup_le le_rfl le_rfl
    have hmem' : M.one ∈ eta hop C.one := hmem
    rw [mem_eta_iff_of_op_self_le hop hc M.one] at hmem'
    exact absurd (hmem'.1 true : (true : Bool) ≤ false) (by decide)
  · intro hcomm
    let c0 : α := (OrderHom.const Bool false, OrderHom.const Bool false)
    let c1 : α := (OrderHom.const Bool true, OrderHom.const Bool true)
    have hmul : S.mul (eta hop c0) (eta hop c1) = S.mul (eta hop c1) (eta hop c0) :=
      hcomm (eta hop c0) (eta hop c1)
    have hmem : M.mul c1 c0 ∈ S.mul (eta hop c1) (eta hop c0) := by
      rw [duoidalDay_mul, mem_duoidalDayMul]
      exact ⟨c1, self_mem_eta hop c1, c0, self_mem_eta hop c0, le_rfl⟩
    rw [← hmul, duoidalDay_mul, mem_duoidalDayMul] at hmem
    obtain ⟨u, hu, v, hv, hle⟩ := hmem
    rw [mem_eta_iff_of_op_self_le hop (sup_le le_rfl le_rfl : op c0 c0 ≤ c0)] at hu
    rw [mem_eta_iff_of_op_self_le hop (sup_le le_rfl le_rfl : op c1 c1 ≤ c1)] at hv
    have h1 : (M.mul c1 c0).1 false ≤ (M.mul u v).1 false := hle.1 false
    have h2 : (M.mul u v).1 false ≤ (M.mul c0 c1).1 false := (M.mul_le_mul hu hv).1 false
    exact absurd (by simpa [M, c0, c1] using h1.trans h2 : (true : Bool) ≤ false) (by decide)

/-- On `(ℕ, min)` with `CommPomonoid.natAdd`, `ClosedLowerSet.distribDayResiduated` upgrades the
non-residuated additive pomonoid `ℕ` to a residuated commutative pomonoid, and `eta_op_le_sup`
is strict: `eta hop (min 0 1) < ClosedLowerSet.sup hop (eta hop 0) (eta hop 1)`. -/
private theorem natMin_natAdd_residuated_witness :
    let op : ℕ → ℕ → ℕ := min
    let hop : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → op a c ≤ op b d :=
      fun hab hcd ↦ min_le_min hab hcd
    let C : CommPomonoid ℕ := CommPomonoid.natAdd
    have hdistrib : ∀ x y z : ℕ, C.mul (op x y) z ≤ op (C.mul x z) (C.mul y z) := by
      intro x y z
      change min x y + z ≤ min (x + z) (y + z)
      omega
    (∃ R : ResiduatedCommPomonoid (ClosedLowerSet op),
        R = distribDayResiduated hop C hdistrib) ∧
      (¬ ∃ R : ResiduatedCommPomonoid ℕ, R.toCommPomonoid = C) ∧
      eta hop (op 0 1) < ClosedLowerSet.sup hop (eta hop 0) (eta hop 1) := by
  intro op hop C hdistrib
  refine ⟨⟨distribDayResiduated hop C hdistrib, rfl⟩,
    CommPomonoid.not_exists_residuated_natAdd, ?_⟩
  rw [lt_iff_le_not_ge]
  refine ⟨eta_op_le_sup hop 0 1, ?_⟩
  intro hle
  have hmem : 1 ∈ eta hop (op 0 1) :=
    hle ((ClosedLowerSet.le_sup_right hop (eta hop 0) (eta hop 1)) (self_mem_eta hop 1))
  rw [mem_eta_iff_of_op_self_le hop (le_rfl : min 0 1 ≤ min 0 1)] at hmem
  dsimp [op] at hmem
  omega

/-- On `ℕ` with non-idempotent `op = (· + ·)`, `eta hop 1 = ⊤`, demonstrating that when
`op x x ≤ x` fails, `eta hop` need not agree with `LowerSet.Iic` and need not be injective. -/
private theorem natAdd_nonIdem_eta_witness :
    let op : ℕ → ℕ → ℕ := (· + ·)
    let hop : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → op a c ≤ op b d :=
      fun hab hcd ↦ Nat.add_le_add hab hcd
    eta hop 1 = ⊤ ∧ eta hop 1 = eta hop 2 ∧ (eta hop 1).toLowerSet ≠ LowerSet.Iic 1 := by
  intro op hop
  have h1top : eta hop 1 = ⊤ := by
    refine le_antisymm le_top ?_
    intro n _
    change n ∈ alpha hop (LowerSet.Iic (1 : ℕ))
    rw [mem_alpha_iff]
    have hex : ∀ m : ℕ, ∃ t : OpTree (LowerSet.Iic (1 : ℕ)), m ≤ t.eval op := by
      intro m
      induction m with
      | zero => exact ⟨OpTree.leaf 1 (LowerSet.mem_Iic_iff.mpr le_rfl), Nat.zero_le 1⟩
      | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨OpTree.node t (OpTree.leaf 1 (LowerSet.mem_Iic_iff.mpr le_rfl)),
          by simp [op]; omega⟩
    exact hex n
  have h2top : eta hop 2 = ⊤ :=
    le_antisymm le_top (h1top ▸ eta_mono hop (by omega : (1 : ℕ) ≤ 2))
  refine ⟨h1top, h1top.trans h2top.symm, ?_⟩
  intro heq
  have h2 : (2 : ℕ) ∈ (eta hop 1).toLowerSet := by
    rw [h1top]
    exact LowerSet.mem_top
  rw [heq, LowerSet.mem_Iic_iff] at h2
  omega

/-- On `Fin 3` with `M.mul x y = if x = 0 ∨ y = 0 then 0 else max x y` (`M.one = 1`) and
`op x y = if x ≤ 1 ∧ y ≤ 1 then 1 else 2`, `op` interchanges over `M` and preserves `M.one`, while
`eta_duoidalDay_mul_le` is strict at `(0, 2)`. -/
private theorem fin3_strict_eta_duoidal_witness :
    let M : Pomonoid (Fin 3) :=
      { mul := fun x y ↦ if x = 0 ∨ y = 0 then 0 else max x y
        one := 1
        mul_assoc' := by decide
        one_mul' := by decide
        mul_one' := by decide
        mul_le_mul' := by decide }
    let op : Fin 3 → Fin 3 → Fin 3 := fun x y ↦ if x ≤ 1 ∧ y ≤ 1 then 1 else 2
    let hop : ∀ {a b c d : Fin 3}, a ≤ b → c ≤ d → op a c ≤ op b d := by decide
    have hduop : ∀ w x y z : Fin 3, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z) := by
      decide
    have hj : op M.one M.one ≤ M.one := by decide
    let S := duoidalDay hop M hduop hj
    eta hop M.one = S.one ∧ eta hop (M.mul 0 2) < S.mul (eta hop 0) (eta hop 2) := by
  intro M op hop hduop hj S
  refine ⟨eta_duoidalDay_one hop M hduop hj, ?_⟩
  rw [lt_iff_le_not_ge]
  refine ⟨eta_duoidalDay_mul_le hop M hduop 0 2, ?_⟩
  intro hle
  have h2 : (2 : Fin 3) ∈ duoidalDayMul hop M hduop (eta hop 0) (eta hop 2) := by
    rw [mem_duoidalDayMul]
    refine ⟨1, ?_, 2, self_mem_eta hop 2, by decide⟩
    change (1 : Fin 3) ∈ alpha hop (LowerSet.Iic (0 : Fin 3))
    rw [mem_alpha_iff]
    exact ⟨OpTree.node (OpTree.leaf 0 (LowerSet.mem_Iic_iff.mpr le_rfl))
      (OpTree.leaf 0 (LowerSet.mem_Iic_iff.mpr le_rfl)), by decide⟩
  have h2' : (2 : Fin 3) ∈ eta hop (M.mul 0 2) := hle h2
  change (2 : Fin 3) ∈ alpha hop (LowerSet.Iic (M.mul 0 2)) at h2'
  rw [mem_alpha_iff] at h2'
  obtain ⟨t, ht⟩ := h2'
  have hbound : ∀ s : OpTree (LowerSet.Iic (M.mul 0 2)), s.eval op ≤ 1 := by
    intro s
    induction s with
    | leaf x hx =>
      have hx0 : x = 0 := by
        have h := LowerSet.mem_Iic_iff.mp hx
        have hm : M.mul 0 2 = 0 := by decide
        rw [hm] at h
        exact le_antisymm h (Fin.zero_le x)
      simp only [OpTree.eval_leaf, hx0]
      decide
    | node l r ihl ihr =>
      simp only [OpTree.eval_node]
      change (if l.eval op ≤ 1 ∧ r.eval op ≤ 1 then (1 : Fin 3) else 2) ≤ 1
      simp [ihl, ihr]
  have h1 : (2 : Fin 3) ≤ 1 := ht.trans (hbound t)
  exact absurd h1 (by decide)

/-- Sharpness of `op M.one M.one ≤ M.one` in `duoidalDay`: on `Bool`, `M = Pomonoid.ofSup Bool`
and `op _ _ = true` satisfy monotonicity and `op`-over-`M` interchange, yet `M.dayOne` fails
`op`-closure. -/
theorem bool_one_op_sharpness :
    let M : Pomonoid Bool := Pomonoid.ofSup Bool
    let op : Bool → Bool → Bool := fun _ _ ↦ true
    (∀ {a b c d : Bool}, a ≤ b → c ≤ d → op a c ≤ op b d) ∧
      (∀ w x y z : Bool, op (M.mul w x) (M.mul y z) ≤ M.mul (op w y) (op x z)) ∧
      ¬ LowerSet.IsOpClosed op M.dayOne := by
  refine ⟨fun {_ _ _ _} _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl, fun hcl ↦ ?_⟩
  have hmem : true ∈ (Pomonoid.ofSup Bool).dayOne :=
    hcl ((Pomonoid.ofSup Bool).mem_dayOne.mpr le_rfl)
      ((Pomonoid.ofSup Bool).mem_dayOne.mpr le_rfl)
  rw [Pomonoid.mem_dayOne, Pomonoid.ofSup_one] at hmem
  exact absurd hmem (by decide)

end ClosedLowerSet

end ConcreteModels

end PaperLib
