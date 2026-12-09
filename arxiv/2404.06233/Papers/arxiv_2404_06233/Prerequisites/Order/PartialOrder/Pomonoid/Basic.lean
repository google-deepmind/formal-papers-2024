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

public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Order

/-!
# Pomonoids, Residuated Commutative Pomonoids, Duoidal Relations, and $*$-Autonomous Posets

This module develops the reusable order-algebraic foundations of partially ordered monoids
(*pomonoids*), residuated commutative pomonoids, duoidal pairs of pomonoids, and $*$-autonomous
partial orders (commutative linear / CL algebras) on an underlying partial order.

## Main definitions

- `PaperLib.Pomonoid`, `PaperLib.CommPomonoid`, `PaperLib.ResiduatedCommPomonoid`:
  explicit monoid, commutative monoid, and residuated commutative monoid structures on a partial
  order `α`, together with bridges (`ofOrderedMonoid`, `ofOrderedAddMonoid`, `ofIsOrderedMonoid`,
  `ofIsOrderedAddMonoid`, `ofCommResiduatedLattice`, `ofCommQuantale`, `ofHeytingAlgebra`,
  `ofOrderedCommGroup`, `ofOrderedAddCommGroup`, `ofInf`, `ofSup`) and constructions (`dual`,
  `reverse`, `prod`, `orderHomComp`).
- `PaperLib.IsDuoidal`: duoidal interchange and unit compatibility between two pomonoids on `α`.
- `PaperLib.StarAutonomousPoset`, `PaperLib.StarAutonomousPoset.IsMix`,
  `PaperLib.StarAutonomousPoset.parr`, `PaperLib.StarAutonomousPoset.parrBotCommPomonoid`,
  `PaperLib.StarAutonomousPoset.parrCommPomonoid`, `PaperLib.StarAutonomousPoset.joinOfMeet`,
  `PaperLib.StarAutonomousPoset.ofBooleanAlgebra`: $*$-autonomous partial orders, mix condition,
  multiplicative disjunction, De Morgan join, and Boolean-algebra bridge.
- Concrete models: `PaperLib.CommPomonoid.natAdd`, `PaperLib.ResiduatedCommPomonoid.intAdd`,
  `PaperLib.ResiduatedCommPomonoid.nonposIntRL`, `PaperLib.StarAutonomousPoset.intAdd`,
  `PaperLib.StarAutonomousPoset.boolAnd`.

## Main results

- `PaperLib.ResiduatedCommPomonoid.galoisConnection_mul_left`,
  `PaperLib.ResiduatedCommPomonoid.galoisConnection_mul_right`,
  `PaperLib.ResiduatedCommPomonoid.himp_himp`, `PaperLib.ResiduatedCommPomonoid.himp_inf`,
  `PaperLib.ResiduatedCommPomonoid.mul_sup`, `PaperLib.ResiduatedCommPomonoid.sup_himp`.
- `PaperLib.IsDuoidal.of_common_unit`, `PaperLib.IsDuoidal.self_of_comm`,
  `PaperLib.IsDuoidal.dual`, `PaperLib.IsDuoidal.reverse`, `PaperLib.IsDuoidal.prod`,
  `PaperLib.IsDuoidal.seq_duoidal_meet`, `PaperLib.IsDuoidal.join_duoidal_seq`.
- `PaperLib.StarAutonomousPoset.linear_distrib`,
  `PaperLib.StarAutonomousPoset.linear_distrib_right`,
  `PaperLib.StarAutonomousPoset.mul_le_parr`, `PaperLib.StarAutonomousPoset.seq_duoidal_parr_bot`,
  `PaperLib.StarAutonomousPoset.seq_duoidal_parr`, `PaperLib.StarAutonomousPoset.join_of_meet`,
  `PaperLib.StarAutonomousPoset.mul_join_distrib`,
  `PaperLib.StarAutonomousPoset.meet_parr_distrib`,
  `PaperLib.StarAutonomousPoset.joinOfMeet_duoidal_seq`.

## References

* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, vol. 151, Elsevier,
  2007.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  vol. 29, American Mathematical Society, 2010.
* M. Barr, *$*$-Autonomous Categories*, Lecture Notes in Mathematics, vol. 752, Springer, 1979.
* M. Barr, *Linear logic, $*$-autonomous categories and cofree coalgebras*, Contemporary
  Mathematics, vol. 92, 1989.
-/

public section

namespace PaperLib

/-! ### Pomonoids -/

/-- A *partially ordered monoid* (*pomonoid*) on a partial order `α` is a monoid `(mul, one)`
whose multiplication `mul` is monotone in both arguments. -/
@[ext]
structure Pomonoid (α : Type*) [PartialOrder α] where
  /-- Binary multiplication on `α`. -/
  mul : α → α → α
  /-- Multiplicative identity element in `α`. -/
  one : α
  /-- Associativity of multiplication. -/
  mul_assoc' : ∀ x y z : α, mul (mul x y) z = mul x (mul y z)
  /-- Left unit law. -/
  one_mul' : ∀ x : α, mul one x = x
  /-- Right unit law. -/
  mul_one' : ∀ x : α, mul x one = x
  /-- Bimonotonicity of multiplication. -/
  mul_le_mul' : ∀ {a b c d : α}, a ≤ b → c ≤ d → mul a c ≤ mul b d

namespace Pomonoid

section Calculus

variable {α : Type*} [PartialOrder α] (M : Pomonoid α)

/-- Associativity of multiplication in a pomonoid. -/
lemma mul_assoc (x y z : α) : M.mul (M.mul x y) z = M.mul x (M.mul y z) := M.mul_assoc' x y z

/-- Left unit law in a pomonoid. -/
@[simp, grind =] lemma one_mul (x : α) : M.mul M.one x = x := M.one_mul' x

/-- Right unit law in a pomonoid. -/
@[simp, grind =] lemma mul_one (x : α) : M.mul x M.one = x := M.mul_one' x

/-- Bimonotonicity of multiplication in a pomonoid. -/
lemma mul_le_mul {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : M.mul a c ≤ M.mul b d :=
  M.mul_le_mul' hab hcd

/-- Monotonicity of pomonoid multiplication in the left argument. -/
lemma mul_le_mul_left {a b : α} (h : a ≤ b) (c : α) : M.mul a c ≤ M.mul b c :=
  M.mul_le_mul h le_rfl

/-- Monotonicity of pomonoid multiplication in the right argument. -/
lemma mul_le_mul_right (a : α) {b c : α} (h : b ≤ c) : M.mul a b ≤ M.mul a c :=
  M.mul_le_mul le_rfl h

/-- Left multiplication by a fixed element is monotone. -/
lemma mul_mono_left (c : α) : Monotone (M.mul · c) := fun _ _ h ↦ M.mul_le_mul_left h c

/-- Right multiplication by a fixed element is monotone. -/
lemma mul_mono_right (a : α) : Monotone (M.mul a ·) := fun _ _ h ↦ M.mul_le_mul_right a h

/-- Multiplying on the right by an element `≥ M.one` increases an element. -/
lemma le_mul_of_one_le_right (a : α) {b : α} (hb : M.one ≤ b) : a ≤ M.mul a b := by
  simpa using M.mul_le_mul_right a hb

/-- Multiplying on the left by an element `≥ M.one` increases an element. -/
lemma le_mul_of_one_le_left {a : α} (ha : M.one ≤ a) (b : α) : b ≤ M.mul a b := by
  simpa using M.mul_le_mul_left ha b

/-- Multiplying on the right by an element `≤ M.one` decreases an element. -/
lemma mul_le_of_le_one_right (a : α) {b : α} (hb : b ≤ M.one) : M.mul a b ≤ a := by
  simpa using M.mul_le_mul_right a hb

/-- Multiplying on the left by an element `≤ M.one` decreases an element. -/
lemma mul_le_of_le_one_left {a : α} (ha : a ≤ M.one) (b : α) : M.mul a b ≤ b := by
  simpa using M.mul_le_mul_left ha b

/-- Closure of `[M.one, ∞)` under pomonoid multiplication. -/
lemma one_le_mul {a b : α} (ha : M.one ≤ a) (hb : M.one ≤ b) : M.one ≤ M.mul a b :=
  ha.trans (M.le_mul_of_one_le_right a hb)

/-- Closure of `(-∞, M.one]` under pomonoid multiplication. -/
lemma mul_le_one {a b : α} (ha : a ≤ M.one) (hb : b ≤ M.one) : M.mul a b ≤ M.one :=
  (M.mul_le_of_le_one_right a hb).trans ha

/-- View a pomonoid structure `M` on `α` as a Mathlib `Monoid α` explicitly. -/
@[expose, instance_reducible]
def toMonoid : Monoid α where
  mul := M.mul
  one := M.one
  mul_assoc := M.mul_assoc
  one_mul := M.one_mul
  mul_one := M.mul_one

end Calculus

section BridgesAndConstructions

/-- Construct a `Pomonoid` from a Mathlib `Monoid` with left and right monotonicity. -/
@[expose]
def ofOrderedMonoid (α : Type*) [PartialOrder α] [Monoid α] [MulLeftMono α] [MulRightMono α] :
    Pomonoid α where
  mul := (· * ·)
  one := 1
  mul_assoc' := _root_.mul_assoc
  one_mul' := _root_.one_mul
  mul_one' := _root_.mul_one
  mul_le_mul' hab hcd := _root_.mul_le_mul' hab hcd

/-- Multiplication in `Pomonoid.ofOrderedMonoid` is `*`. -/
@[simp, grind =] lemma ofOrderedMonoid_mul (α : Type*) [PartialOrder α] [Monoid α]
    [MulLeftMono α] [MulRightMono α] (x y : α) : (ofOrderedMonoid α).mul x y = x * y := rfl

/-- Unit in `Pomonoid.ofOrderedMonoid` is `1`. -/
@[simp, grind =] lemma ofOrderedMonoid_one (α : Type*) [PartialOrder α] [Monoid α]
    [MulLeftMono α] [MulRightMono α] : (ofOrderedMonoid α).one = 1 := rfl

/-- Construct a `Pomonoid` from a Mathlib `AddMonoid` with left and right monotonicity. -/
@[expose]
def ofOrderedAddMonoid (α : Type*) [PartialOrder α] [AddMonoid α] [AddLeftMono α]
    [AddRightMono α] : Pomonoid α where
  mul := (· + ·)
  one := 0
  mul_assoc' := add_assoc
  one_mul' := zero_add
  mul_one' := add_zero
  mul_le_mul' hab hcd := add_le_add hab hcd

/-- Multiplication in `Pomonoid.ofOrderedAddMonoid` is `+`. -/
@[simp, grind =] lemma ofOrderedAddMonoid_mul (α : Type*) [PartialOrder α] [AddMonoid α]
    [AddLeftMono α] [AddRightMono α] (x y : α) : (ofOrderedAddMonoid α).mul x y = x + y := rfl

/-- Unit in `Pomonoid.ofOrderedAddMonoid` is `0`. -/
@[simp, grind =] lemma ofOrderedAddMonoid_one (α : Type*) [PartialOrder α] [AddMonoid α]
    [AddLeftMono α] [AddRightMono α] : (ofOrderedAddMonoid α).one = 0 := rfl

/-- Order-dual pomonoid on `αᵒᵈ` with the same multiplication and unit. -/
@[expose]
def dual {α : Type*} [PartialOrder α] (M : Pomonoid α) : Pomonoid αᵒᵈ where
  mul x y := OrderDual.toDual (M.mul (OrderDual.ofDual x) (OrderDual.ofDual y))
  one := OrderDual.toDual M.one
  mul_assoc' x y z := by
    change OrderDual.toDual (M.mul (M.mul _ _) _) = OrderDual.toDual (M.mul _ (M.mul _ _))
    rw [M.mul_assoc]
  one_mul' x := by
    change OrderDual.toDual (M.mul M.one _) = x
    simp
  mul_one' x := by
    change OrderDual.toDual (M.mul _ M.one) = x
    simp
  mul_le_mul' hab hcd := M.mul_le_mul hab hcd

/-- Multiplication in `M.dual` agrees with `M.mul` via `OrderDual`. -/
@[simp, grind =] lemma dual_mul {α : Type*} [PartialOrder α] (M : Pomonoid α) (x y : αᵒᵈ) :
    M.dual.mul x y = OrderDual.toDual (M.mul (OrderDual.ofDual x) (OrderDual.ofDual y)) := rfl

/-- Unit in `M.dual` is `OrderDual.toDual M.one`. -/
@[simp, grind =] lemma dual_one {α : Type*} [PartialOrder α] (M : Pomonoid α) :
    M.dual.one = OrderDual.toDual M.one := rfl

/-- Multiplication-reversed (opposite) pomonoid on `α` with `mul x y = M.mul y x`. -/
@[expose]
def reverse {α : Type*} [PartialOrder α] (M : Pomonoid α) : Pomonoid α where
  mul x y := M.mul y x
  one := M.one
  mul_assoc' x y z := (M.mul_assoc z y x).symm
  one_mul' x := M.mul_one x
  mul_one' x := M.one_mul x
  mul_le_mul' hab hcd := M.mul_le_mul hcd hab

/-- Multiplication in `M.reverse` swaps arguments of `M.mul`. -/
@[simp, grind =] lemma reverse_mul {α : Type*} [PartialOrder α] (M : Pomonoid α) (x y : α) :
    M.reverse.mul x y = M.mul y x := rfl

/-- Unit in `M.reverse` equals `M.one`. -/
@[simp, grind =] lemma reverse_one {α : Type*} [PartialOrder α] (M : Pomonoid α) :
    M.reverse.one = M.one := rfl

/-- Direct product of two pomonoids on `α × β`. -/
@[expose]
def prod {α β : Type*} [PartialOrder α] [PartialOrder β] (M : Pomonoid α) (N : Pomonoid β) :
    Pomonoid (α × β) where
  mul x y := (M.mul x.1 y.1, N.mul x.2 y.2)
  one := (M.one, N.one)
  mul_assoc' x y z := Prod.ext (M.mul_assoc x.1 y.1 z.1) (N.mul_assoc x.2 y.2 z.2)
  one_mul' x := Prod.ext (M.one_mul x.1) (N.one_mul x.2)
  mul_one' x := Prod.ext (M.mul_one x.1) (N.mul_one x.2)
  mul_le_mul' hab hcd := ⟨M.mul_le_mul hab.1 hcd.1, N.mul_le_mul hab.2 hcd.2⟩

/-- Multiplication in `M.prod N` is coordinatewise. -/
@[simp, grind =] lemma prod_mul {α β : Type*} [PartialOrder α] [PartialOrder β]
    (M : Pomonoid α) (N : Pomonoid β) (x y : α × β) :
    (M.prod N).mul x y = (M.mul x.1 y.1, N.mul x.2 y.2) := rfl

/-- Unit in `M.prod N` is `(M.one, N.one)`. -/
@[simp, grind =] lemma prod_one {α β : Type*} [PartialOrder α] [PartialOrder β]
    (M : Pomonoid α) (N : Pomonoid β) : (M.prod N).one = (M.one, N.one) := rfl

/-- Endomorphism pomonoid `(α →o α, ∘, id)` of monotone self-maps under pointwise order. -/
@[expose]
def orderHomComp (α : Type*) [PartialOrder α] : Pomonoid (α →o α) where
  mul f g := f.comp g
  one := OrderHom.id
  mul_assoc' _ _ _ := rfl
  one_mul' _ := rfl
  mul_one' _ := rfl
  mul_le_mul' {_ f₂ g₁ _} hf hg x := (hf (g₁ x)).trans (f₂.monotone (hg x))

/-- Multiplication in `Pomonoid.orderHomComp` is `OrderHom.comp`. -/
@[simp, grind =] lemma orderHomComp_mul (α : Type*) [PartialOrder α] (f g : α →o α) :
    (orderHomComp α).mul f g = f.comp g := rfl

/-- Unit in `Pomonoid.orderHomComp` is `OrderHom.id`. -/
@[simp, grind =] lemma orderHomComp_one (α : Type*) [PartialOrder α] :
    (orderHomComp α).one = OrderHom.id := rfl

end BridgesAndConstructions

section SemilatticePomonoids

/-- Any meet-semilattice with top carries a canonical pomonoid `(⊓, ⊤)`. -/
@[expose]
def ofInf (α : Type*) [SemilatticeInf α] [OrderTop α] : Pomonoid α where
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc' := inf_assoc
  one_mul' := top_inf_eq
  mul_one' := inf_top_eq
  mul_le_mul' hab hcd := inf_le_inf hab hcd

/-- Multiplication in `Pomonoid.ofInf` is binary meet `⊓`. -/
@[simp, grind =] lemma ofInf_mul (α : Type*) [SemilatticeInf α] [OrderTop α] (x y : α) :
    (ofInf α).mul x y = x ⊓ y := rfl

/-- Unit in `Pomonoid.ofInf` is `⊤`. -/
@[simp, grind =] lemma ofInf_one (α : Type*) [SemilatticeInf α] [OrderTop α] :
    (ofInf α).one = ⊤ := rfl

/-- Any join-semilattice with bottom carries a canonical pomonoid `(⊔, ⊥)`. -/
@[expose]
def ofSup (α : Type*) [SemilatticeSup α] [OrderBot α] : Pomonoid α where
  mul := (· ⊔ ·)
  one := ⊥
  mul_assoc' := sup_assoc
  one_mul' := bot_sup_eq
  mul_one' := sup_bot_eq
  mul_le_mul' hab hcd := sup_le_sup hab hcd

/-- Multiplication in `Pomonoid.ofSup` is binary join `⊔`. -/
@[simp, grind =] lemma ofSup_mul (α : Type*) [SemilatticeSup α] [OrderBot α] (x y : α) :
    (ofSup α).mul x y = x ⊔ y := rfl

/-- Unit in `Pomonoid.ofSup` is `⊥`. -/
@[simp, grind =] lemma ofSup_one (α : Type*) [SemilatticeSup α] [OrderBot α] :
    (ofSup α).one = ⊥ := rfl

end SemilatticePomonoids

end Pomonoid

/-! ### Commutative Pomonoids -/

/-- A *commutative pomonoid* on a partial order `α` is a pomonoid whose multiplication is
commutative. -/
@[ext]
structure CommPomonoid (α : Type*) [PartialOrder α] extends Pomonoid α where
  /-- Commutativity of multiplication. -/
  mul_comm' : ∀ x y : α, mul x y = mul y x

namespace CommPomonoid

section Calculus

variable {α : Type*} [PartialOrder α] (C : CommPomonoid α)

/-- Commutativity of multiplication in a commutative pomonoid. -/
lemma mul_comm (x y : α) : C.mul x y = C.mul y x := C.mul_comm' x y

/-- View a commutative pomonoid `C` as a Mathlib `CommMonoid α` explicitly. -/
@[expose, instance_reducible]
def toCommMonoid : CommMonoid α where
  __ := C.toPomonoid.toMonoid
  mul_comm := C.mul_comm

end Calculus

section BridgesAndConstructions

/-- Construct a `CommPomonoid` from a Mathlib `[CommMonoid α]` `[IsOrderedMonoid α]`. -/
@[expose]
def ofIsOrderedMonoid (α : Type*) [PartialOrder α] [CommMonoid α] [IsOrderedMonoid α] :
    CommPomonoid α where
  __ := Pomonoid.ofOrderedMonoid α
  mul_comm' := _root_.mul_comm

/-- Underlying pomonoid of `CommPomonoid.ofIsOrderedMonoid` is `Pomonoid.ofOrderedMonoid`. -/
@[simp, grind =] lemma ofIsOrderedMonoid_toPomonoid (α : Type*) [PartialOrder α] [CommMonoid α]
    [IsOrderedMonoid α] : (ofIsOrderedMonoid α).toPomonoid = Pomonoid.ofOrderedMonoid α := rfl

/-- Construct a `CommPomonoid` from a Mathlib `[AddCommMonoid α]` `[IsOrderedAddMonoid α]`. -/
@[expose]
def ofIsOrderedAddMonoid (α : Type*) [PartialOrder α] [AddCommMonoid α] [IsOrderedAddMonoid α] :
    CommPomonoid α where
  __ := Pomonoid.ofOrderedAddMonoid α
  mul_comm' := add_comm

/-- Underlying pomonoid of `CommPomonoid.ofIsOrderedAddMonoid` is
`Pomonoid.ofOrderedAddMonoid`. -/
@[simp, grind =] lemma ofIsOrderedAddMonoid_toPomonoid (α : Type*) [PartialOrder α]
    [AddCommMonoid α] [IsOrderedAddMonoid α] :
    (ofIsOrderedAddMonoid α).toPomonoid = Pomonoid.ofOrderedAddMonoid α := rfl

/-- Order-dual commutative pomonoid on `αᵒᵈ`. -/
@[expose]
def dual {α : Type*} [PartialOrder α] (C : CommPomonoid α) : CommPomonoid αᵒᵈ where
  __ := C.toPomonoid.dual
  mul_comm' x y := congrArg OrderDual.toDual (C.mul_comm (OrderDual.ofDual x) (OrderDual.ofDual y))

/-- Underlying pomonoid of `C.dual` is `C.toPomonoid.dual`. -/
@[simp, grind =] lemma dual_toPomonoid {α : Type*} [PartialOrder α] (C : CommPomonoid α) :
    C.dual.toPomonoid = C.toPomonoid.dual := rfl

/-- Direct product of two commutative pomonoids on `α × β`. -/
@[expose]
def prod {α β : Type*} [PartialOrder α] [PartialOrder β]
    (C₁ : CommPomonoid α) (C₂ : CommPomonoid β) : CommPomonoid (α × β) where
  __ := C₁.toPomonoid.prod C₂.toPomonoid
  mul_comm' x y := Prod.ext (C₁.mul_comm x.1 y.1) (C₂.mul_comm x.2 y.2)

/-- Underlying pomonoid of `C₁.prod C₂` is `C₁.toPomonoid.prod C₂.toPomonoid`. -/
@[simp, grind =] lemma prod_toPomonoid {α β : Type*} [PartialOrder α] [PartialOrder β]
    (C₁ : CommPomonoid α) (C₂ : CommPomonoid β) :
    (C₁.prod C₂).toPomonoid = C₁.toPomonoid.prod C₂.toPomonoid := rfl

end BridgesAndConstructions

section SemilatticeCommPomonoids

/-- Any meet-semilattice with top carries a canonical commutative pomonoid `(⊓, ⊤)`. -/
@[expose]
def ofInf (α : Type*) [SemilatticeInf α] [OrderTop α] : CommPomonoid α where
  __ := Pomonoid.ofInf α
  mul_comm' := inf_comm

/-- Underlying pomonoid of `CommPomonoid.ofInf` is `Pomonoid.ofInf`. -/
@[simp, grind =] lemma ofInf_toPomonoid (α : Type*) [SemilatticeInf α] [OrderTop α] :
    (ofInf α).toPomonoid = Pomonoid.ofInf α := rfl

/-- Any join-semilattice with bottom carries a canonical commutative pomonoid `(⊔, ⊥)`. -/
@[expose]
def ofSup (α : Type*) [SemilatticeSup α] [OrderBot α] : CommPomonoid α where
  __ := Pomonoid.ofSup α
  mul_comm' := sup_comm

/-- Underlying pomonoid of `CommPomonoid.ofSup` is `Pomonoid.ofSup`. -/
@[simp, grind =] lemma ofSup_toPomonoid (α : Type*) [SemilatticeSup α] [OrderBot α] :
    (ofSup α).toPomonoid = Pomonoid.ofSup α := rfl

end SemilatticeCommPomonoids

end CommPomonoid

/-! ### Residuated Commutative Pomonoids -/

/-- A *residuated commutative pomonoid* on a partial order `α` is a commutative pomonoid equipped
with a residual operation `himp` satisfying `mul x y ≤ z ↔ x ≤ himp y z`. -/
@[ext]
structure ResiduatedCommPomonoid (α : Type*) [PartialOrder α] extends CommPomonoid α where
  /-- Residual (linear implication) operation `y ⊸ z` on `α`. -/
  himp : α → α → α
  /-- Residuation adjunction `mul x y ≤ z ↔ x ≤ himp y z`. -/
  mul_le_iff_le_himp' : ∀ x y z : α, mul x y ≤ z ↔ x ≤ himp y z

namespace ResiduatedCommPomonoid

section Calculus

variable {α : Type*} [PartialOrder α] (R : ResiduatedCommPomonoid α)

/-- Fundamental residuation equivalence: `R.mul x y ≤ z ↔ x ≤ R.himp y z`. -/
lemma mul_le_iff_le_himp (x y z : α) : R.mul x y ≤ z ↔ x ≤ R.himp y z :=
  R.mul_le_iff_le_himp' x y z

/-- Residuation oriented with `himp` on the left: `x ≤ R.himp y z ↔ R.mul x y ≤ z`. -/
lemma le_himp_iff {x y z : α} : x ≤ R.himp y z ↔ R.mul x y ≤ z :=
  (R.mul_le_iff_le_himp x y z).symm

/-- Symmetric residuation equivalence: `y ≤ R.himp x z ↔ R.mul x y ≤ z`. -/
lemma le_himp_iff_right {x y z : α} : y ≤ R.himp x z ↔ R.mul x y ≤ z := by
  rw [R.le_himp_iff, R.mul_comm]

/-- Right-multiplication by `y` and implication from `y` form a Galois connection. -/
theorem galoisConnection_mul_right (y : α) :
    GaloisConnection (fun x ↦ R.mul x y) (R.himp y) :=
  fun x z ↦ R.mul_le_iff_le_himp x y z

/-- Left-multiplication by `x` and implication from `x` form a Galois connection. -/
theorem galoisConnection_mul_left (x : α) : GaloisConnection (R.mul x) (R.himp x) :=
  fun y z ↦ by rw [R.mul_comm x y]; exact R.mul_le_iff_le_himp y x z

/-- Modus ponens in the left factor: `R.mul (R.himp y z) y ≤ z`. -/
@[simp] lemma himp_mul_le (y z : α) : R.mul (R.himp y z) y ≤ z :=
  (R.galoisConnection_mul_right y).l_u_le z

/-- Modus ponens in the right factor: `R.mul x (R.himp x z) ≤ z`. -/
@[simp] lemma mul_himp_le (x z : α) : R.mul x (R.himp x z) ≤ z :=
  (R.galoisConnection_mul_left x).l_u_le z

/-- Unit of residuation: `x ≤ R.himp y (R.mul x y)`. -/
lemma le_himp_mul (x y : α) : x ≤ R.himp y (R.mul x y) :=
  (R.galoisConnection_mul_right y).le_u_l x

/-- Order characterization via the residual: `R.one ≤ R.himp x y ↔ x ≤ y`. -/
@[simp, grind =] lemma one_le_himp_iff {x y : α} : R.one ≤ R.himp x y ↔ x ≤ y := by
  rw [R.le_himp_iff, R.one_mul]

/-- Reflexivity inequality for the residual: `R.one ≤ R.himp x x`. -/
lemma one_le_himp_self (x : α) : R.one ≤ R.himp x x := R.one_le_himp_iff.mpr le_rfl

/-- Implication from the monoidal unit is the identity: `R.himp R.one x = x`. -/
@[simp, grind =] lemma himp_one_left (x : α) : R.himp R.one x = x :=
  le_antisymm (by simpa using R.himp_mul_le R.one x) (R.le_himp_iff.mpr (by simp))

/-- `R.himp` is antitone in its first argument. -/
lemma himp_anti_left {x y : α} (h : x ≤ y) (z : α) : R.himp y z ≤ R.himp x z :=
  R.le_himp_iff.mpr ((R.mul_le_mul_right (R.himp y z) h).trans (R.himp_mul_le y z))

/-- `R.himp` is monotone in its second argument. -/
lemma himp_mono_right (x : α) {y z : α} (h : y ≤ z) : R.himp x y ≤ R.himp x z :=
  (R.galoisConnection_mul_left x).monotone_u h

/-- Mixed variance of `R.himp`. -/
lemma himp_mono {x₁ x₂ y₁ y₂ : α} (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) :
    R.himp x₁ y₁ ≤ R.himp x₂ y₂ :=
  (R.himp_anti_left hx y₁).trans (R.himp_mono_right x₂ hy)

/-- Currying identity for residuals: `R.himp x (R.himp y z) = R.himp (R.mul x y) z`. -/
theorem himp_himp (x y z : α) : R.himp x (R.himp y z) = R.himp (R.mul x y) z := by
  apply le_antisymm
  · rw [R.le_himp_iff, ← R.mul_assoc, R.mul_le_iff_le_himp, R.mul_comm _ x]
    exact R.mul_himp_le x (R.himp y z)
  · rw [R.le_himp_iff, R.le_himp_iff, R.mul_assoc, R.mul_comm x y]
    exact R.himp_mul_le (R.mul y x) z

/-- Argument swap for iterated residuals: `R.himp x (R.himp y z) = R.himp y (R.himp x z)`. -/
lemma himp_comm_curry (x y z : α) : R.himp x (R.himp y z) = R.himp y (R.himp x z) := by
  rw [R.himp_himp, R.mul_comm x y, ← R.himp_himp]

/-- Composition inequality for residuals: `R.mul (R.himp x y) (R.himp y z) ≤ R.himp x z`. -/
lemma mul_himp_trans (x y z : α) : R.mul (R.himp x y) (R.himp y z) ≤ R.himp x z := by
  rw [R.le_himp_iff, R.mul_comm (R.mul _ _) x, ← R.mul_assoc]
  exact (R.mul_le_mul_left (R.mul_himp_le x y) (R.himp y z)).trans (R.mul_himp_le y z)

/-- Uniqueness of residuals in any commutative pomonoid. -/
theorem himp_unique {y z q : α} (h : ∀ x : α, R.mul x y ≤ z ↔ x ≤ q) : R.himp y z = q :=
  le_antisymm ((h (R.himp y z)).mp (R.himp_mul_le y z)) (R.le_himp_iff.mpr ((h q).mpr le_rfl))

end Calculus

section SemilatticeInfCalculus

variable {α : Type*} [SemilatticeInf α] (R : ResiduatedCommPomonoid α)

/-- Residuals distribute over binary meets in the second argument. -/
@[simp, grind =] theorem himp_inf (x y z : α) : R.himp x (y ⊓ z) = R.himp x y ⊓ R.himp x z :=
  (R.galoisConnection_mul_left x).u_inf

end SemilatticeInfCalculus

section SemilatticeSupCalculus

variable {α : Type*} [SemilatticeSup α] (R : ResiduatedCommPomonoid α)

/-- Multiplication distributes over binary joins on the left. -/
@[simp, grind =] theorem mul_sup (x y z : α) : R.mul x (y ⊔ z) = R.mul x y ⊔ R.mul x z :=
  (R.galoisConnection_mul_left x).l_sup

/-- Multiplication distributes over binary joins on the right. -/
@[simp, grind =] theorem sup_mul (x y z : α) : R.mul (x ⊔ y) z = R.mul x z ⊔ R.mul y z :=
  (R.galoisConnection_mul_right z).l_sup

end SemilatticeSupCalculus

section LatticeCalculus

variable {α : Type*} [Lattice α] (R : ResiduatedCommPomonoid α)

/-- Residuals convert binary joins in the first argument into binary meets. -/
@[simp, grind =] theorem sup_himp (x y z : α) : R.himp (x ⊔ y) z = R.himp x z ⊓ R.himp y z := by
  refine le_antisymm (le_inf (R.himp_anti_left le_sup_left z) (R.himp_anti_left le_sup_right z)) ?_
  rw [R.le_himp_iff, R.mul_sup]
  exact sup_le ((R.mul_le_mul_left inf_le_left x).trans (R.himp_mul_le x z))
    ((R.mul_le_mul_left inf_le_right y).trans (R.himp_mul_le y z))

end LatticeCalculus

section Bridges

/-- Every commutative `ResiduatedLattice` induces a `ResiduatedCommPomonoid`. -/
@[expose]
def ofCommResiduatedLattice (α : Type*) [ResiduatedLattice α]
    (hcomm : ResiduatedLattice.IsComm α) : ResiduatedCommPomonoid α where
  mul := (· * ·)
  one := 1
  mul_assoc' := _root_.mul_assoc
  one_mul' := _root_.one_mul
  mul_one' := _root_.mul_one
  mul_le_mul' hab hcd := ResiduatedLattice.mul_le_mul hab hcd
  mul_comm' := hcomm
  himp := ldiv
  mul_le_iff_le_himp' x y z := by
    rw [hcomm x y]
    exact ResiduatedLattice.mul_le_iff_le_ldiv y x z

/-- Multiplication in `ResiduatedCommPomonoid.ofCommResiduatedLattice` is `*`. -/
@[simp, grind =] lemma ofCommResiduatedLattice_mul (α : Type*) [ResiduatedLattice α]
    (hcomm : ResiduatedLattice.IsComm α) (x y : α) :
    (ofCommResiduatedLattice α hcomm).mul x y = x * y := rfl

/-- Unit in `ResiduatedCommPomonoid.ofCommResiduatedLattice` is `1`. -/
@[simp, grind =] lemma ofCommResiduatedLattice_one (α : Type*) [ResiduatedLattice α]
    (hcomm : ResiduatedLattice.IsComm α) : (ofCommResiduatedLattice α hcomm).one = 1 := rfl

/-- Residual in `ResiduatedCommPomonoid.ofCommResiduatedLattice` is `ldiv`. -/
@[simp, grind =] lemma ofCommResiduatedLattice_himp (α : Type*) [ResiduatedLattice α]
    (hcomm : ResiduatedLattice.IsComm α) (y z : α) :
    (ofCommResiduatedLattice α hcomm).himp y z = ldiv y z := rfl

/-- Every commutative unital quantale induces a `ResiduatedCommPomonoid`. -/
@[expose]
def ofCommQuantale (α : Type*) [CommMonoid α] [CompleteLattice α] [IsQuantale α] :
    ResiduatedCommPomonoid α where
  mul := (· * ·)
  one := 1
  mul_assoc' := _root_.mul_assoc
  one_mul' := _root_.one_mul
  mul_one' := _root_.mul_one
  mul_le_mul' hab hcd := _root_.mul_le_mul' hab hcd
  mul_comm' := _root_.mul_comm
  himp := Quantale.rightMulResiduation
  mul_le_iff_le_himp' x y z := by
    rw [_root_.mul_comm x y]
    exact (Quantale.rightMulResiduation_le_iff_mul_le).symm

/-- Residual in `ResiduatedCommPomonoid.ofCommQuantale` is `Quantale.rightMulResiduation`. -/
@[simp, grind =] lemma ofCommQuantale_himp (α : Type*) [CommMonoid α] [CompleteLattice α]
    [IsQuantale α] (y z : α) :
    (ofCommQuantale α).himp y z = Quantale.rightMulResiduation y z := rfl

/-- Every `HeytingAlgebra` induces a `ResiduatedCommPomonoid` with `(⊓, ⊤, ⇨)`. -/
@[expose]
def ofHeytingAlgebra (α : Type*) [HeytingAlgebra α] : ResiduatedCommPomonoid α where
  __ := CommPomonoid.ofInf α
  himp := (· ⇨ ·)
  mul_le_iff_le_himp' x y z := (_root_.le_himp_iff (a := x) (b := y) (c := z)).symm

/-- Underlying commutative pomonoid of `ofHeytingAlgebra` is `CommPomonoid.ofInf`. -/
@[simp, grind =] lemma ofHeytingAlgebra_toCommPomonoid (α : Type*) [HeytingAlgebra α] :
    (ofHeytingAlgebra α).toCommPomonoid = CommPomonoid.ofInf α := rfl

/-- Residual in `ofHeytingAlgebra` is `⇨`. -/
@[simp, grind =] lemma ofHeytingAlgebra_himp (α : Type*) [HeytingAlgebra α] (y z : α) :
    (ofHeytingAlgebra α).himp y z = (y ⇨ z) := rfl

/-- Every ordered commutative group induces a `ResiduatedCommPomonoid` with `himp y z = y⁻¹ * z`. -/
@[expose]
def ofOrderedCommGroup (α : Type*) [CommGroup α] [PartialOrder α] [IsOrderedMonoid α] :
    ResiduatedCommPomonoid α where
  __ := CommPomonoid.ofIsOrderedMonoid α
  himp y z := y⁻¹ * z
  mul_le_iff_le_himp' x y z := by
    change x * y ≤ z ↔ x ≤ y⁻¹ * z
    rw [_root_.mul_comm x y]
    exact (le_inv_mul_iff_mul_le).symm

/-- Residual in `ofOrderedCommGroup` is `y⁻¹ * z`. -/
@[simp, grind =] lemma ofOrderedCommGroup_himp (α : Type*) [CommGroup α] [PartialOrder α]
    [IsOrderedMonoid α] (y z : α) : (ofOrderedCommGroup α).himp y z = y⁻¹ * z := rfl

/-- Every ordered additive commutative group induces a `ResiduatedCommPomonoid` with
`himp y z = -y + z`. -/
@[expose]
def ofOrderedAddCommGroup (α : Type*) [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] :
    ResiduatedCommPomonoid α where
  __ := CommPomonoid.ofIsOrderedAddMonoid α
  himp y z := -y + z
  mul_le_iff_le_himp' x y z := by
    change x + y ≤ z ↔ x ≤ -y + z
    rw [add_comm x y]
    exact (le_neg_add_iff_add_le).symm

/-- Residual in `ofOrderedAddCommGroup` is `-y + z`. -/
@[simp, grind =] lemma ofOrderedAddCommGroup_himp (α : Type*) [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] (y z : α) :
    (ofOrderedAddCommGroup α).himp y z = -y + z := rfl

/-- Direct product of two residuated commutative pomonoids. -/
@[expose]
def prod {α β : Type*} [PartialOrder α] [PartialOrder β]
    (R₁ : ResiduatedCommPomonoid α) (R₂ : ResiduatedCommPomonoid β) :
    ResiduatedCommPomonoid (α × β) where
  __ := R₁.toCommPomonoid.prod R₂.toCommPomonoid
  himp y z := (R₁.himp y.1 z.1, R₂.himp y.2 z.2)
  mul_le_iff_le_himp' x y z :=
    and_congr (R₁.mul_le_iff_le_himp x.1 y.1 z.1) (R₂.mul_le_iff_le_himp x.2 y.2 z.2)

/-- Residual in `R₁.prod R₂` is coordinatewise. -/
@[simp, grind =] lemma prod_himp {α β : Type*} [PartialOrder α] [PartialOrder β]
    (R₁ : ResiduatedCommPomonoid α) (R₂ : ResiduatedCommPomonoid β) (y z : α × β) :
    (R₁.prod R₂).himp y z = (R₁.himp y.1 z.1, R₂.himp y.2 z.2) := rfl

end Bridges

end ResiduatedCommPomonoid

/-! ### Duoidal Relations Between Pomonoids -/

/-- A pomonoid `M₁` is *duoidal over* a pomonoid `M₂` on a partial order `α` when the interchange
inequality `M₁.mul (M₂.mul w x) (M₂.mul y z) ≤ M₂.mul (M₁.mul w y) (M₁.mul x z)` and the three
unit compatibility inequalities `M₁.mul M₂.one M₂.one ≤ M₂.one`, `M₁.one ≤ M₂.mul M₁.one M₁.one`,
and `M₁.one ≤ M₂.one` hold. -/
structure IsDuoidal {α : Type*} [PartialOrder α] (M₁ M₂ : Pomonoid α) : Prop where
  /-- Interchange (medial) inequality between `M₁` and `M₂`. -/
  interchange : ∀ w x y z : α,
    M₁.mul (M₂.mul w x) (M₂.mul y z) ≤ M₂.mul (M₁.mul w y) (M₁.mul x z)
  /-- Closure of `M₂.one` under `M₁.mul`. -/
  one₂_mul_le : M₁.mul M₂.one M₂.one ≤ M₂.one
  /-- Sub-idempotence of `M₁.one` under `M₂.mul`. -/
  one₁_le_seq : M₁.one ≤ M₂.mul M₁.one M₁.one
  /-- Unit comparison `M₁.one ≤ M₂.one`. -/
  one₁_le_one₂ : M₁.one ≤ M₂.one

/-- Definitional equation for `IsDuoidal`. -/
lemma isDuoidal_def {α : Type*} [PartialOrder α] (M₁ M₂ : Pomonoid α) :
    IsDuoidal M₁ M₂ =
      ((∀ w x y z : α, M₁.mul (M₂.mul w x) (M₂.mul y z) ≤ M₂.mul (M₁.mul w y) (M₁.mul x z)) ∧
        M₁.mul M₂.one M₂.one ≤ M₂.one ∧
        M₁.one ≤ M₂.mul M₁.one M₁.one ∧
        M₁.one ≤ M₂.one) :=
  propext
    ⟨fun h ↦ ⟨h.interchange, h.one₂_mul_le, h.one₁_le_seq, h.one₁_le_one₂⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Unfolding equivalence for `IsDuoidal`. -/
@[grind =] lemma isDuoidal_iff {α : Type*} [PartialOrder α] (M₁ M₂ : Pomonoid α) :
    IsDuoidal M₁ M₂ ↔
      (∀ w x y z : α, M₁.mul (M₂.mul w x) (M₂.mul y z) ≤ M₂.mul (M₁.mul w y) (M₁.mul x z)) ∧
        M₁.mul M₂.one M₂.one ≤ M₂.one ∧
        M₁.one ≤ M₂.mul M₁.one M₁.one ∧
        M₁.one ≤ M₂.one :=
  ⟨fun h ↦ ⟨h.interchange, h.one₂_mul_le, h.one₁_le_seq, h.one₁_le_one₂⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsDuoidal

section General

variable {α : Type*} [PartialOrder α]

/-- When two pomonoids share a common unit, interchange alone suffices for duoidality. -/
theorem of_common_unit {M₁ M₂ : Pomonoid α} (hone : M₁.one = M₂.one)
    (hinter : ∀ w x y z : α,
      M₁.mul (M₂.mul w x) (M₂.mul y z) ≤ M₂.mul (M₁.mul w y) (M₁.mul x z)) :
    IsDuoidal M₁ M₂ where
  interchange := hinter
  one₂_mul_le := by rw [← hone, M₁.one_mul]
  one₁_le_seq := by rw [hone, M₂.one_mul]
  one₁_le_one₂ := hone.le

/-- Any commutative pomonoid is duoidal over itself. -/
theorem self_of_comm (C : CommPomonoid α) : IsDuoidal C.toPomonoid C.toPomonoid :=
  of_common_unit rfl fun w x y z ↦ by
    show C.mul (C.mul w x) (C.mul y z) ≤ C.mul (C.mul w y) (C.mul x z)
    rw [C.mul_assoc, C.mul_assoc, C.mul_comm x (C.mul y z), C.mul_assoc, C.mul_comm z x,
      ← C.mul_assoc y x z]

/-- Order-duality reverses the duoidal relation between two pomonoids. -/
theorem dual {M₁ M₂ : Pomonoid α} (h : IsDuoidal M₁ M₂) : IsDuoidal M₂.dual M₁.dual where
  interchange w x y z := by
    change M₁.mul (M₂.mul (OrderDual.ofDual w) (OrderDual.ofDual y))
      (M₂.mul (OrderDual.ofDual x) (OrderDual.ofDual z)) ≤
      M₂.mul (M₁.mul (OrderDual.ofDual w) (OrderDual.ofDual x))
        (M₁.mul (OrderDual.ofDual y) (OrderDual.ofDual z))
    exact h.interchange _ _ _ _
  one₂_mul_le := h.one₁_le_seq
  one₁_le_seq := h.one₂_mul_le
  one₁_le_one₂ := h.one₁_le_one₂

/-- Multiplication reversal preserves the duoidal relation. -/
theorem reverse {M₁ M₂ : Pomonoid α} (h : IsDuoidal M₁ M₂) :
    IsDuoidal M₁.reverse M₂.reverse where
  interchange w x y z := h.interchange z y x w
  one₂_mul_le := h.one₂_mul_le
  one₁_le_seq := h.one₁_le_seq
  one₁_le_one₂ := h.one₁_le_one₂

/-- Product of two duoidal pairs of pomonoids is duoidal. -/
theorem prod {β : Type*} [PartialOrder β] {M₁ M₂ : Pomonoid α} {N₁ N₂ : Pomonoid β}
    (h₁ : IsDuoidal M₁ M₂) (h₂ : IsDuoidal N₁ N₂) :
    IsDuoidal (M₁.prod N₁) (M₂.prod N₂) where
  interchange w x y z := ⟨h₁.interchange w.1 x.1 y.1 z.1, h₂.interchange w.2 x.2 y.2 z.2⟩
  one₂_mul_le := ⟨h₁.one₂_mul_le, h₂.one₂_mul_le⟩
  one₁_le_seq := ⟨h₁.one₁_le_seq, h₂.one₁_le_seq⟩
  one₁_le_one₂ := ⟨h₁.one₁_le_one₂, h₂.one₁_le_one₂⟩

end General

section LatticeDuoidal

/-- Meet-interchange inequality `M.mul (w ⊓ x) (y ⊓ z) ≤ M.mul w y ⊓ M.mul x z`. -/
lemma mul_inf_interchange {α : Type*} [SemilatticeInf α] (M : Pomonoid α) (w x y z : α) :
    M.mul (w ⊓ x) (y ⊓ z) ≤ M.mul w y ⊓ M.mul x z :=
  le_inf (M.mul_le_mul inf_le_left inf_le_left) (M.mul_le_mul inf_le_right inf_le_right)

/-- Any pomonoid `M` on a meet-semilattice with top is duoidal over `(⊓, ⊤)`. -/
theorem seq_duoidal_meet {α : Type*} [SemilatticeInf α] [OrderTop α] (M : Pomonoid α) :
    IsDuoidal M (Pomonoid.ofInf α) where
  interchange := mul_inf_interchange M
  one₂_mul_le := le_top
  one₁_le_seq := le_inf le_rfl le_rfl
  one₁_le_one₂ := le_top

/-- Join-interchange inequality `M.mul w x ⊔ M.mul y z ≤ M.mul (w ⊔ y) (x ⊔ z)`. -/
lemma sup_mul_interchange {α : Type*} [SemilatticeSup α] (M : Pomonoid α) (w x y z : α) :
    M.mul w x ⊔ M.mul y z ≤ M.mul (w ⊔ y) (x ⊔ z) :=
  sup_le (M.mul_le_mul le_sup_left le_sup_left) (M.mul_le_mul le_sup_right le_sup_right)

/-- On any join-semilattice with bottom, `(⊔, ⊥)` is duoidal over every pomonoid `M`. -/
theorem join_duoidal_seq {α : Type*} [SemilatticeSup α] [OrderBot α] (M : Pomonoid α) :
    IsDuoidal (Pomonoid.ofSup α) M where
  interchange := sup_mul_interchange M
  one₂_mul_le := sup_le le_rfl le_rfl
  one₁_le_seq := bot_le
  one₁_le_one₂ := bot_le

end LatticeDuoidal

end IsDuoidal

/-! ### $*$-Autonomous Partial Orders -/

/-- A *$*$-autonomous partial order* (CL-algebra) on a partial order `α` is a commutative pomonoid
equipped with an antitone involution `neg` satisfying `mul x y ≤ neg z ↔ x ≤ neg (mul y z)`. -/
@[ext]
structure StarAutonomousPoset (α : Type*) [PartialOrder α] extends CommPomonoid α where
  /-- Linear negation / dualizing involution on `α`. -/
  neg : α → α
  /-- Antitonicity of negation. -/
  neg_anti' : ∀ {x y : α}, x ≤ y → neg y ≤ neg x
  /-- Involutivity of negation. -/
  neg_neg' : ∀ x : α, neg (neg x) = x
  /-- Dualizing residuation law `mul x y ≤ neg z ↔ x ≤ neg (mul y z)`. -/
  mul_le_neg_iff' : ∀ x y z : α, mul x y ≤ neg z ↔ x ≤ neg (mul y z)

namespace StarAutonomousPoset

section BasicNegAndResidual

variable {α : Type*} [PartialOrder α] (S : StarAutonomousPoset α)

/-- A $*$-autonomous partial order satisfies the *mix* rule when `S.neg S.one = S.one`. -/
@[expose]
def IsMix : Prop := S.neg S.one = S.one

/-- Definitional equation for `StarAutonomousPoset.IsMix`. -/
lemma isMix_def : S.IsMix = (S.neg S.one = S.one) := rfl

/-- Characterization of `StarAutonomousPoset.IsMix`. -/
@[simp, grind =] lemma isMix_iff : S.IsMix ↔ S.neg S.one = S.one := Iff.rfl

/-- Antitonicity of linear negation in a $*$-autonomous partial order. -/
lemma neg_anti {x y : α} (h : x ≤ y) : S.neg y ≤ S.neg x := S.neg_anti' h

/-- Double negation identity `S.neg (S.neg x) = x`. -/
@[simp, grind =] lemma neg_neg (x : α) : S.neg (S.neg x) = x := S.neg_neg' x

/-- Dualizing residuation law `S.mul x y ≤ S.neg z ↔ x ≤ S.neg (S.mul y z)`. -/
lemma mul_le_neg_iff (x y z : α) : S.mul x y ≤ S.neg z ↔ x ≤ S.neg (S.mul y z) :=
  S.mul_le_neg_iff' x y z

/-- Linear negation reverses order bijectively. -/
@[simp, grind =] lemma neg_le_neg_iff {x y : α} : S.neg x ≤ S.neg y ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using S.neg_anti h, S.neg_anti⟩

/-- Contraposition equivalence with `neg` on the right of `≤`. -/
lemma le_neg_iff {x y : α} : x ≤ S.neg y ↔ y ≤ S.neg x := by
  rw [← S.neg_le_neg_iff, S.neg_neg]

/-- Contraposition equivalence with `neg` on the left of `≤`. -/
lemma neg_le_iff {x y : α} : S.neg x ≤ y ↔ S.neg y ≤ x := by
  rw [← S.neg_le_neg_iff, S.neg_neg]

/-- Linear negation is injective. -/
lemma neg_injective : Function.Injective S.neg := fun x y h ↦ by
  have hx := congrArg S.neg h
  simpa using hx

/-- Equality cancellation for linear negation. -/
@[simp, grind =] lemma neg_inj {x y : α} : S.neg x = S.neg y ↔ x = y := S.neg_injective.eq_iff

/-- Linear negation is surjective. -/
lemma neg_surjective : Function.Surjective S.neg := fun x ↦ ⟨S.neg x, S.neg_neg x⟩

/-- Linear negation packaged as an order isomorphism `α ≃o αᵒᵈ`. -/
@[expose]
def negOrderIso : α ≃o αᵒᵈ where
  toFun x := OrderDual.toDual (S.neg x)
  invFun x := S.neg (OrderDual.ofDual x)
  left_inv := S.neg_neg
  right_inv x := by
    change OrderDual.toDual (S.neg (S.neg (OrderDual.ofDual x))) = x
    simp
  map_rel_iff' := S.neg_le_neg_iff

/-- Application of `S.negOrderIso`. -/
@[simp, grind =] lemma negOrderIso_apply (x : α) :
    S.negOrderIso x = OrderDual.toDual (S.neg x) := rfl

/-- Application of `S.negOrderIso.symm`. -/
@[simp, grind =] lemma negOrderIso_symm_apply (x : αᵒᵈ) :
    S.negOrderIso.symm x = S.neg (OrderDual.ofDual x) := rfl

/-- Canonical `ResiduatedCommPomonoid` induced by `himp y z = S.neg (S.mul y (S.neg z))`. -/
@[expose]
def toResiduatedCommPomonoid : ResiduatedCommPomonoid α where
  __ := S.toCommPomonoid
  himp y z := S.neg (S.mul y (S.neg z))
  mul_le_iff_le_himp' x y z := by
    conv_lhs => rw [← S.neg_neg z]
    exact S.mul_le_neg_iff x y (S.neg z)

/-- Residual in `S.toResiduatedCommPomonoid` is `S.neg (S.mul y (S.neg z))`. -/
@[simp, grind =] lemma toResiduatedCommPomonoid_himp (y z : α) :
    S.toResiduatedCommPomonoid.himp y z = S.neg (S.mul y (S.neg z)) := rfl

end BasicNegAndResidual

section ParrAndLinearDistrib

variable {α : Type*} [PartialOrder α] (S : StarAutonomousPoset α)

/-- Multiplicative disjunction (*parr*): `S.parr x y = S.neg (S.mul (S.neg x) (S.neg y))`. -/
@[expose]
def parr (x y : α) : α := S.neg (S.mul (S.neg x) (S.neg y))

/-- Definitional unfolding of `StarAutonomousPoset.parr`. -/
lemma parr_def (x y : α) : S.parr x y = S.neg (S.mul (S.neg x) (S.neg y)) := rfl

/-- Negation of `parr`: `S.neg (S.parr x y) = S.mul (S.neg x) (S.neg y)`. -/
@[simp, grind =] lemma neg_parr (x y : α) : S.neg (S.parr x y) = S.mul (S.neg x) (S.neg y) := by
  rw [parr_def, neg_neg]

/-- De Morgan law for `mul`: `S.neg (S.mul x y) = S.parr (S.neg x) (S.neg y)`. -/
@[simp, grind =] lemma neg_mul (x y : α) : S.neg (S.mul x y) = S.parr (S.neg x) (S.neg y) := by
  rw [parr_def, neg_neg, neg_neg]

/-- Commutativity of `parr`. -/
lemma parr_comm (x y : α) : S.parr x y = S.parr y x := by rw [parr_def, S.mul_comm, ← parr_def]

/-- Associativity of `parr`. -/
lemma parr_assoc (x y z : α) : S.parr (S.parr x y) z = S.parr x (S.parr y z) := by
  simp only [parr_def, neg_neg]
  rw [S.mul_assoc]

/-- Left unit law of `parr` with respect to `S.neg S.one`. -/
@[simp, grind =] lemma parr_neg_one_left (x : α) : S.parr (S.neg S.one) x = x := by simp [parr_def]

/-- Right unit law of `parr` with respect to `S.neg S.one`. -/
@[simp, grind =] lemma parr_neg_one_right (x : α) : S.parr x (S.neg S.one) = x := by simp [parr_def]

/-- Bimonotonicity of `parr`. -/
lemma parr_le_parr {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : S.parr a c ≤ S.parr b d :=
  S.neg_anti (S.mul_le_mul (S.neg_anti hab) (S.neg_anti hcd))

/-- Monotonicity of `parr` in the left argument. -/
lemma parr_le_parr_left {a b : α} (h : a ≤ b) (c : α) : S.parr a c ≤ S.parr b c :=
  S.parr_le_parr h le_rfl

/-- Monotonicity of `parr` in the right argument. -/
lemma parr_le_parr_right (a : α) {b c : α} (h : b ≤ c) : S.parr a b ≤ S.parr a c :=
  S.parr_le_parr le_rfl h

/-- Adjunction characterization of `parr`: `x ≤ S.parr y z ↔ S.mul (S.neg y) x ≤ z`. -/
lemma le_parr_iff_mul_neg_le {x y z : α} : x ≤ S.parr y z ↔ S.mul (S.neg y) x ≤ z := by
  rw [parr_def, S.mul_comm (S.neg y) x]
  conv_rhs => rw [← S.neg_neg z]
  exact (S.mul_le_neg_iff x (S.neg y) (S.neg z)).symm

/-- Linear implication expressed via `parr` and `neg`: `himp y z = S.parr (S.neg y) z`. -/
lemma himp_eq_parr_neg (y z : α) :
    S.toResiduatedCommPomonoid.himp y z = S.parr (S.neg y) z := by
  rw [toResiduatedCommPomonoid_himp, parr_def, neg_neg]

/-- Unconditional commutative pomonoid `(S.parr, S.neg S.one)` on `α`. -/
@[expose]
def parrBotCommPomonoid : CommPomonoid α where
  mul := S.parr
  one := S.neg S.one
  mul_assoc' := S.parr_assoc
  one_mul' := S.parr_neg_one_left
  mul_one' := S.parr_neg_one_right
  mul_le_mul' := S.parr_le_parr
  mul_comm' := S.parr_comm

/-- Multiplication in `S.parrBotCommPomonoid` is `S.parr`. -/
@[simp, grind =] lemma parrBotCommPomonoid_mul (x y : α) :
    S.parrBotCommPomonoid.mul x y = S.parr x y := rfl

/-- Unit in `S.parrBotCommPomonoid` is `S.neg S.one`. -/
@[simp, grind =] lemma parrBotCommPomonoid_one :
    S.parrBotCommPomonoid.one = S.neg S.one := rfl

/-- Left unit law of `parr` under `S.IsMix`. -/
@[grind =] lemma parr_unit_left (hmix : S.IsMix) (x : α) : S.parr S.one x = x := by
  rw [← hmix, parr_neg_one_left]

/-- Right unit law of `parr` under `S.IsMix`. -/
@[grind =] lemma parr_unit_right (hmix : S.IsMix) (x : α) : S.parr x S.one = x := by
  rw [← hmix, parr_neg_one_right]

/-- Commutative pomonoid `(S.parr, S.one)` on `α` when `S.IsMix` holds. -/
@[expose]
def parrCommPomonoid (hmix : S.IsMix) : CommPomonoid α where
  mul := S.parr
  one := S.one
  mul_assoc' := S.parr_assoc
  one_mul' := S.parr_unit_left hmix
  mul_one' := S.parr_unit_right hmix
  mul_le_mul' := S.parr_le_parr
  mul_comm' := S.parr_comm

/-- Multiplication in `S.parrCommPomonoid hmix` is `S.parr`. -/
@[simp, grind =] lemma parrCommPomonoid_mul (hmix : S.IsMix) (x y : α) :
    (S.parrCommPomonoid hmix).mul x y = S.parr x y := rfl

/-- Unit in `S.parrCommPomonoid hmix` is `S.one`. -/
@[simp, grind =] lemma parrCommPomonoid_one (hmix : S.IsMix) :
    (S.parrCommPomonoid hmix).one = S.one := rfl

/-- Linear distributivity: `S.mul x (S.parr y z) ≤ S.parr (S.mul x y) z`. -/
theorem linear_distrib (x y z : α) : S.mul x (S.parr y z) ≤ S.parr (S.mul x y) z := by
  have hxy : S.mul (S.neg (S.mul x y)) x ≤ S.neg y :=
    (S.mul_le_neg_iff _ _ _).mpr (by rw [S.mul_comm x y])
  have hxyz : S.mul x (S.mul (S.neg (S.mul x y)) (S.neg z)) ≤ S.mul (S.neg y) (S.neg z) := by
    rw [← S.mul_assoc, S.mul_comm x (S.neg (S.mul x y))]
    exact S.mul_le_mul hxy le_rfl
  rw [S.mul_comm x (S.parr y z), parr_def]
  exact (S.mul_le_neg_iff _ _ _).mpr (S.neg_anti hxyz)

/-- Symmetric linear distributivity: `S.mul (S.parr x y) z ≤ S.parr x (S.mul y z)`. -/
theorem linear_distrib_right (x y z : α) : S.mul (S.parr x y) z ≤ S.parr x (S.mul y z) := by
  rw [S.mul_comm, S.parr_comm x y, S.parr_comm x (S.mul y z), S.mul_comm y z]
  exact S.linear_distrib z y x

/-- Under `S.IsMix`, multiplicative conjunction implies multiplicative disjunction. -/
theorem mul_le_parr (hmix : S.IsMix) (x y : α) : S.mul x y ≤ S.parr x y := by
  have h := S.linear_distrib x S.one y
  simpa [S.parr_unit_left hmix] using h

end ParrAndLinearDistrib

section SelfDualSeq

variable {α : Type*} [PartialOrder α] (S : StarAutonomousPoset α)

/-- Any self-dual pomonoid `seq` on `S` satisfies `S.neg seq.one = seq.one`. -/
lemma neg_unit_of_selfDual (seq : Pomonoid α)
    (hself : ∀ x y : α, S.neg (seq.mul x y) = seq.mul (S.neg x) (S.neg y)) :
    S.neg seq.one = seq.one := by
  have h : seq.mul (S.neg seq.one) seq.one = seq.one := by
    calc
      seq.mul (S.neg seq.one) seq.one = seq.mul (S.neg seq.one) (S.neg (S.neg seq.one)) := by
        rw [S.neg_neg]
      _ = S.neg (seq.mul seq.one (S.neg seq.one)) := (hself _ _).symm
      _ = seq.one := by rw [seq.one_mul, S.neg_neg]
  simpa using h

/-- Under `S.IsMix`, any self-dual pomonoid `seq` with `S.toPomonoid` duoidal over `seq` satisfies
`seq.one = S.one`. -/
lemma one_eq_of_isDuoidal_of_selfDual (hmix : S.IsMix) (seq : Pomonoid α)
    (hduoidal : IsDuoidal S.toPomonoid seq)
    (hself : ∀ x y : α, S.neg (seq.mul x y) = seq.mul (S.neg x) (S.neg y)) :
    seq.one = S.one := by
  apply le_antisymm _ hduoidal.one₁_le_one₂
  calc
    seq.one = S.neg seq.one := (S.neg_unit_of_selfDual seq hself).symm
    _ ≤ S.neg S.one := S.neg_anti hduoidal.one₁_le_one₂
    _ = S.one := hmix

/-- If `S.toPomonoid` is duoidal over a self-dual pomonoid `seq`, then `seq` is duoidal over
`S.parrBotCommPomonoid.toPomonoid`. -/
theorem seq_duoidal_parr_bot (seq : Pomonoid α) (hduoidal : IsDuoidal S.toPomonoid seq)
    (hself : ∀ x y : α, S.neg (seq.mul x y) = seq.mul (S.neg x) (S.neg y)) :
    IsDuoidal seq S.parrBotCommPomonoid.toPomonoid where
  interchange w x y z := by
    change seq.mul (S.parr w x) (S.parr y z) ≤ S.parr (seq.mul w y) (seq.mul x z)
    rw [parr_def, parr_def, ← hself, parr_def, hself w y, hself x z]
    exact S.neg_anti (hduoidal.interchange (S.neg w) (S.neg y) (S.neg x) (S.neg z))
  one₂_mul_le := by
    change seq.mul (S.neg S.one) (S.neg S.one) ≤ S.neg S.one
    rw [← hself]
    exact S.neg_anti hduoidal.one₁_le_seq
  one₁_le_seq := by
    change seq.one ≤ S.parr seq.one seq.one
    rw [parr_def, S.le_neg_iff, S.neg_unit_of_selfDual seq hself]
    exact hduoidal.one₂_mul_le
  one₁_le_one₂ := by
    change seq.one ≤ S.neg S.one
    rw [← S.neg_unit_of_selfDual seq hself]
    exact S.neg_anti hduoidal.one₁_le_one₂

/-- If `S` satisfies `IsMix` and `S.toPomonoid` is duoidal over a self-dual pomonoid `seq`, then
`seq` is duoidal over `(S.parrCommPomonoid hmix).toPomonoid`. -/
theorem seq_duoidal_parr (hmix : S.IsMix) (seq : Pomonoid α)
    (hduoidal : IsDuoidal S.toPomonoid seq)
    (hself : ∀ x y : α, S.neg (seq.mul x y) = seq.mul (S.neg x) (S.neg y)) :
    IsDuoidal seq (S.parrCommPomonoid hmix).toPomonoid := by
  have hb := S.seq_duoidal_parr_bot seq hduoidal hself
  refine ⟨hb.interchange, ?_, hb.one₁_le_seq, ?_⟩
  · have h := hb.one₂_mul_le
    change seq.mul (S.neg S.one) (S.neg S.one) ≤ S.neg S.one at h
    rw [hmix] at h
    exact h
  · have h := hb.one₁_le_one₂
    change seq.one ≤ S.neg S.one at h
    rw [hmix] at h
    exact h

end SelfDualSeq

section SemilatticeInfCalculus

variable {α : Type*} [SemilatticeInf α] (S : StarAutonomousPoset α)

/-- Binary join induced by binary meet via De Morgan duality:
`S.joinOfMeet x y = S.neg (S.neg x ⊓ S.neg y)`. -/
@[expose]
def joinOfMeet (x y : α) : α := S.neg (S.neg x ⊓ S.neg y)

/-- Definitional unfolding of `StarAutonomousPoset.joinOfMeet`. -/
lemma joinOfMeet_def (x y : α) : S.joinOfMeet x y = S.neg (S.neg x ⊓ S.neg y) := rfl

/-- Universal property of `S.joinOfMeet` as least upper bound. -/
@[simp, grind =] lemma joinOfMeet_le_iff {x y z : α} : S.joinOfMeet x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  rw [joinOfMeet_def, S.neg_le_iff, le_inf_iff, S.neg_le_neg_iff, S.neg_le_neg_iff]

/-- Universal property of `S.joinOfMeet` stated as `IsLUB`. -/
theorem join_of_meet (x y : α) : IsLUB ({x, y} : Set α) (S.joinOfMeet x y) := by
  refine ⟨?_, ?_⟩
  · rintro z (rfl | rfl)
    · exact (S.joinOfMeet_le_iff.mp le_rfl).1
    · exact (S.joinOfMeet_le_iff.mp le_rfl).2
  · intro z hz
    exact S.joinOfMeet_le_iff.mpr ⟨hz (by simp), hz (by simp)⟩

/-- Left injection into `S.joinOfMeet`. -/
lemma le_joinOfMeet_left (x y : α) : x ≤ S.joinOfMeet x y := (S.joinOfMeet_le_iff.mp le_rfl).1

/-- Right injection into `S.joinOfMeet`. -/
lemma le_joinOfMeet_right (x y : α) : y ≤ S.joinOfMeet x y := (S.joinOfMeet_le_iff.mp le_rfl).2

/-- Introduction rule for `S.joinOfMeet x y ≤ z`. -/
lemma joinOfMeet_le {x y z : α} (hx : x ≤ z) (hy : y ≤ z) : S.joinOfMeet x y ≤ z :=
  S.joinOfMeet_le_iff.mpr ⟨hx, hy⟩

/-- Commutativity of `S.joinOfMeet`. -/
lemma joinOfMeet_comm (x y : α) : S.joinOfMeet x y = S.joinOfMeet y x := by
  rw [joinOfMeet_def, inf_comm, ← joinOfMeet_def]

/-- Associativity of `S.joinOfMeet`. -/
lemma joinOfMeet_assoc (x y z : α) :
    S.joinOfMeet (S.joinOfMeet x y) z = S.joinOfMeet x (S.joinOfMeet y z) := by
  simp only [joinOfMeet_def, neg_neg]
  rw [inf_assoc]

/-- De Morgan law converting binary meets into `joinOfMeet`. -/
@[grind =] lemma neg_inf_eq_joinOfMeet (x y : α) :
    S.neg (x ⊓ y) = S.joinOfMeet (S.neg x) (S.neg y) := by
  rw [joinOfMeet_def, neg_neg, neg_neg]

/-- De Morgan law converting `joinOfMeet` into binary meets. -/
@[grind =] lemma neg_joinOfMeet (x y : α) : S.neg (S.joinOfMeet x y) = S.neg x ⊓ S.neg y := by
  rw [joinOfMeet_def, neg_neg]

/-- Full `Lattice α` structure induced on a meet-semilattice by `S.joinOfMeet`. -/
@[expose, instance_reducible]
def latticeOfSemilatticeInf : Lattice α where
  sup := S.joinOfMeet
  le_sup_left := S.le_joinOfMeet_left
  le_sup_right := S.le_joinOfMeet_right
  sup_le _ _ _ hx hy := S.joinOfMeet_le hx hy

/-- Multiplicative conjunction distributes over `S.joinOfMeet` on the left. -/
theorem mul_join_distrib (x y z : α) :
    S.mul x (S.joinOfMeet y z) = S.joinOfMeet (S.mul x y) (S.mul x z) := by
  apply le_antisymm
  · rw [S.mul_comm x (S.joinOfMeet y z), ← S.neg_neg (S.joinOfMeet (S.mul x y) (S.mul x z)),
      S.mul_le_neg_iff]
    refine S.joinOfMeet_le ?_ ?_
    · rw [← S.mul_le_neg_iff, S.neg_neg, S.mul_comm y x]
      exact S.le_joinOfMeet_left _ _
    · rw [← S.mul_le_neg_iff, S.neg_neg, S.mul_comm z x]
      exact S.le_joinOfMeet_right _ _
  · exact S.joinOfMeet_le (S.mul_le_mul_right x (S.le_joinOfMeet_left y z))
      (S.mul_le_mul_right x (S.le_joinOfMeet_right y z))

/-- Multiplicative conjunction distributes over `S.joinOfMeet` on the right. -/
theorem join_mul_distrib (x y z : α) :
    S.mul (S.joinOfMeet x y) z = S.joinOfMeet (S.mul x z) (S.mul y z) := by
  rw [S.mul_comm, S.mul_join_distrib, S.mul_comm z x, S.mul_comm z y]

/-- Binary meets distribute over `S.parr` on the left:
`S.parr x z ⊓ S.parr y z = S.parr (x ⊓ y) z`. -/
theorem meet_parr_distrib (x y z : α) : S.parr x z ⊓ S.parr y z = S.parr (x ⊓ y) z := by
  apply le_antisymm _
    (le_inf (S.parr_le_parr_left inf_le_left z) (S.parr_le_parr_left inf_le_right z))
  rw [S.parr_comm (x ⊓ y) z, S.le_parr_iff_mul_neg_le]
  refine le_inf ?_ ?_
  · rw [← S.le_parr_iff_mul_neg_le, S.parr_comm z x]
    exact inf_le_left
  · rw [← S.le_parr_iff_mul_neg_le, S.parr_comm z y]
    exact inf_le_right

/-- Binary meets distribute over `S.parr` on the right:
`S.parr x y ⊓ S.parr x z = S.parr x (y ⊓ z)`. -/
theorem parr_meet_distrib (x y z : α) : S.parr x y ⊓ S.parr x z = S.parr x (y ⊓ z) := by
  rw [S.parr_comm x y, S.parr_comm x z, S.parr_comm x (y ⊓ z)]
  exact S.meet_parr_distrib y z x

/-- Interchange inequality between `S.joinOfMeet` and any pomonoid `seq` on `α`. -/
lemma joinOfMeet_duoidal_interchange (seq : Pomonoid α) (w x y z : α) :
    S.joinOfMeet (seq.mul w x) (seq.mul y z) ≤ seq.mul (S.joinOfMeet w y) (S.joinOfMeet x z) :=
  S.joinOfMeet_le
    (seq.mul_le_mul (S.le_joinOfMeet_left w y) (S.le_joinOfMeet_left x z))
    (seq.mul_le_mul (S.le_joinOfMeet_right w y) (S.le_joinOfMeet_right x z))

end SemilatticeInfCalculus

section SemilatticeInfTopCalculus

variable {α : Type*} [SemilatticeInf α] [OrderTop α] (S : StarAutonomousPoset α)

/-- In a $*$-autonomous meet-semilattice with top, `S.neg ⊤` is the bottom element. -/
lemma neg_top_le (x : α) : S.neg ⊤ ≤ x := by rw [S.neg_le_iff]; exact le_top

/-- Commutative pomonoid `(S.joinOfMeet, S.neg ⊤)` on a $*$-autonomous meet-semilattice with
top. -/
@[expose]
def joinOfMeetCommPomonoid : CommPomonoid α where
  mul := S.joinOfMeet
  one := S.neg ⊤
  mul_assoc' := S.joinOfMeet_assoc
  one_mul' x := le_antisymm (S.joinOfMeet_le (S.neg_top_le x) le_rfl)
    (S.le_joinOfMeet_right _ _)
  mul_one' x := le_antisymm (S.joinOfMeet_le le_rfl (S.neg_top_le x))
    (S.le_joinOfMeet_left _ _)
  mul_le_mul' {_ b _ d} hab hcd :=
    S.joinOfMeet_le (hab.trans (S.le_joinOfMeet_left b d))
      (hcd.trans (S.le_joinOfMeet_right b d))
  mul_comm' := S.joinOfMeet_comm

/-- Multiplication in `S.joinOfMeetCommPomonoid` is `S.joinOfMeet`. -/
@[simp, grind =] lemma joinOfMeetCommPomonoid_mul (x y : α) :
    S.joinOfMeetCommPomonoid.mul x y = S.joinOfMeet x y := rfl

/-- Unit in `S.joinOfMeetCommPomonoid` is `S.neg ⊤`. -/
@[simp, grind =] lemma joinOfMeetCommPomonoid_one :
    S.joinOfMeetCommPomonoid.one = S.neg ⊤ := rfl

/-- In a $*$-autonomous meet-semilattice with top, `(S.joinOfMeet, S.neg ⊤)` is duoidal over any
pomonoid `seq`. -/
theorem joinOfMeet_duoidal_seq (seq : Pomonoid α) :
    IsDuoidal S.joinOfMeetCommPomonoid.toPomonoid seq where
  interchange := S.joinOfMeet_duoidal_interchange seq
  one₂_mul_le := S.joinOfMeet_le le_rfl le_rfl
  one₁_le_seq := S.neg_top_le _
  one₁_le_one₂ := S.neg_top_le _

end SemilatticeInfTopCalculus

section LatticeCalculus

variable {α : Type*} [Lattice α] (S : StarAutonomousPoset α)

/-- De Morgan law on a $*$-autonomous lattice: `S.neg (x ⊓ y) = S.neg x ⊔ S.neg y`. -/
@[simp, grind =] lemma neg_inf (x y : α) : S.neg (x ⊓ y) = S.neg x ⊔ S.neg y := by
  apply le_antisymm
  · rw [S.neg_le_iff, le_inf_iff]
    exact ⟨S.neg_le_iff.mpr le_sup_left, S.neg_le_iff.mpr le_sup_right⟩
  · exact sup_le (S.neg_anti inf_le_left) (S.neg_anti inf_le_right)

/-- De Morgan law on a $*$-autonomous lattice: `S.neg (x ⊔ y) = S.neg x ⊓ S.neg y`. -/
@[simp, grind =] lemma neg_sup (x y : α) : S.neg (x ⊔ y) = S.neg x ⊓ S.neg y := by
  rw [← S.neg_inj, S.neg_neg, S.neg_inf, S.neg_neg, S.neg_neg]

/-- On a lattice, `S.joinOfMeet` coincides with the lattice join `⊔`. -/
@[simp, grind =] lemma joinOfMeet_eq_sup (x y : α) : S.joinOfMeet x y = x ⊔ y := by
  rw [joinOfMeet_def, S.neg_inf, S.neg_neg, S.neg_neg]

/-- Multiplication distributes over lattice joins on the left in a $*$-autonomous lattice. -/
theorem mul_sup_distrib (x y z : α) : S.mul x (y ⊔ z) = S.mul x y ⊔ S.mul x z := by
  simpa only [joinOfMeet_eq_sup] using S.mul_join_distrib x y z

/-- Multiplication distributes over lattice joins on the right in a $*$-autonomous lattice. -/
theorem sup_mul_distrib (x y z : α) : S.mul (x ⊔ y) z = S.mul x z ⊔ S.mul y z := by
  simpa only [joinOfMeet_eq_sup] using S.join_mul_distrib x y z

end LatticeCalculus

section BooleanBridge

/-- Any `BooleanAlgebra` carries a canonical $*$-autonomous partial order `(⊓, ⊤, compl)`. -/
@[expose]
def ofBooleanAlgebra (α : Type*) [BooleanAlgebra α] : StarAutonomousPoset α where
  __ := CommPomonoid.ofInf α
  neg := compl
  neg_anti' h := compl_le_compl h
  neg_neg' := compl_compl
  mul_le_neg_iff' x y z := by
    change x ⊓ y ≤ zᶜ ↔ x ≤ (y ⊓ z)ᶜ
    rw [compl_inf, sup_comm, ← himp_eq, _root_.le_himp_iff]

/-- Underlying commutative pomonoid of `ofBooleanAlgebra` is `CommPomonoid.ofInf`. -/
@[simp, grind =] lemma ofBooleanAlgebra_toCommPomonoid (α : Type*) [BooleanAlgebra α] :
    (ofBooleanAlgebra α).toCommPomonoid = CommPomonoid.ofInf α := rfl

/-- Negation in `ofBooleanAlgebra` is `compl`. -/
@[simp, grind =] lemma ofBooleanAlgebra_neg (α : Type*) [BooleanAlgebra α] (x : α) :
    (ofBooleanAlgebra α).neg x = xᶜ := rfl

/-- Multiplicative disjunction `parr` in `ofBooleanAlgebra` is `⊔`. -/
@[simp, grind =] lemma ofBooleanAlgebra_parr (α : Type*) [BooleanAlgebra α] (x y : α) :
    (ofBooleanAlgebra α).parr x y = x ⊔ y := by
  change (xᶜ ⊓ yᶜ)ᶜ = x ⊔ y
  rw [compl_inf, compl_compl, compl_compl]

/-- No nontrivial Boolean algebra satisfies `IsMix`, since `⊤ᶜ = ⊥ ≠ ⊤`. -/
theorem ofBooleanAlgebra_not_isMix (α : Type*) [BooleanAlgebra α] [Nontrivial α] :
    ¬ (ofBooleanAlgebra α).IsMix := by
  intro h
  have htop : (⊤ : α)ᶜ = ⊤ := h
  rw [compl_top] at htop
  exact bot_ne_top htop

end BooleanBridge

end StarAutonomousPoset

/-! ### Concrete Benchmark Models and Separation Witnesses -/

section ConcreteModels

namespace CommPomonoid

/-- The additive natural numbers `(ℕ, +, 0)` as a nontrivial commutative pomonoid. -/
@[expose]
def natAdd : CommPomonoid ℕ := CommPomonoid.ofIsOrderedAddMonoid ℕ

/-- Underlying pomonoid of `CommPomonoid.natAdd` is `Pomonoid.ofOrderedAddMonoid ℕ`. -/
@[simp, grind =] lemma natAdd_toPomonoid : natAdd.toPomonoid = Pomonoid.ofOrderedAddMonoid ℕ := rfl

/-- `CommPomonoid.natAdd` is not residuated, witnessing `CommPomonoid ⊋ ResiduatedCommPomonoid`. -/
theorem not_exists_residuated_natAdd :
    ¬ ∃ R : ResiduatedCommPomonoid ℕ, R.toCommPomonoid = natAdd := by
  rintro ⟨R, hR⟩
  have h1 : R.mul 0 5 ≤ 2 := (R.mul_le_iff_le_himp 0 5 2).mpr (Nat.zero_le _)
  simp [hR, natAdd] at h1

end CommPomonoid

namespace ResiduatedCommPomonoid

/-- The additive integers `(ℤ, +, 0, fun y z ↦ -y + z)` as a nontrivial residuated commutative
pomonoid. -/
@[expose]
def intAdd : ResiduatedCommPomonoid ℤ := ResiduatedCommPomonoid.ofOrderedAddCommGroup ℤ

/-- Underlying commutative pomonoid of `ResiduatedCommPomonoid.intAdd`. -/
@[simp, grind =] lemma intAdd_toCommPomonoid :
    intAdd.toCommPomonoid = CommPomonoid.ofIsOrderedAddMonoid ℤ := rfl

/-- Residual in `ResiduatedCommPomonoid.intAdd` is `-y + z`. -/
@[simp, grind =] lemma intAdd_himp (y z : ℤ) : intAdd.himp y z = -y + z := rfl

/-- The non-positive integers `ResiduatedLattice.NonposIntRL` as a nontrivial residuated
commutative pomonoid. -/
@[expose]
def nonposIntRL : ResiduatedCommPomonoid ResiduatedLattice.NonposIntRL :=
  ResiduatedCommPomonoid.ofCommResiduatedLattice
    ResiduatedLattice.NonposIntRL ResiduatedLattice.NonposIntRL.isComm

/-- `ResiduatedCommPomonoid.nonposIntRL` cannot carry a `StarAutonomousPoset` structure,
witnessing `ResiduatedCommPomonoid ⊋ StarAutonomousPoset`. -/
theorem not_exists_starAutonomous_nonposIntRL :
    ¬ ∃ S : StarAutonomousPoset ResiduatedLattice.NonposIntRL,
      S.toCommPomonoid = nonposIntRL.toCommPomonoid := by
  rintro ⟨S, _⟩
  let topEl : ResiduatedLattice.NonposIntRL := ⟨0, le_rfl⟩
  let botCand : ResiduatedLattice.NonposIntRL := S.neg topEl
  have hbelow : ∀ y : ResiduatedLattice.NonposIntRL, botCand ≤ y := by
    intro y
    have hy : S.neg y ≤ topEl := (S.neg y).2
    simpa [botCand, S.neg_neg] using S.neg_anti hy
  let smaller : ResiduatedLattice.NonposIntRL := ⟨botCand.1 - 1, by have h := botCand.2; omega⟩
  have hle : botCand.1 ≤ smaller.1 := hbelow smaller
  have hval : botCand.1 ≤ botCand.1 - 1 := hle
  omega

end ResiduatedCommPomonoid

namespace StarAutonomousPoset

/-- The additive integers `(ℤ, +, 0, -)` as a nontrivial $*$-autonomous partial order satisfying
`IsMix`. -/
@[expose]
def intAdd : StarAutonomousPoset ℤ where
  __ := CommPomonoid.ofIsOrderedAddMonoid ℤ
  neg x := -x
  neg_anti' h := Int.neg_le_neg h
  neg_neg' := Int.neg_neg
  mul_le_neg_iff' x y z := by
    change x + y ≤ -z ↔ x ≤ -(y + z)
    omega

/-- Underlying commutative pomonoid of `StarAutonomousPoset.intAdd`. -/
@[simp, grind =] lemma intAdd_toCommPomonoid :
    intAdd.toCommPomonoid = CommPomonoid.ofIsOrderedAddMonoid ℤ := rfl

/-- Negation in `StarAutonomousPoset.intAdd` is `-x`. -/
@[simp, grind =] lemma intAdd_neg (x : ℤ) : intAdd.neg x = -x := rfl

/-- `StarAutonomousPoset.intAdd` satisfies `IsMix`. -/
theorem intAdd_isMix : intAdd.IsMix := by simp [IsMix]

/-- Multiplicative disjunction `parr` on `StarAutonomousPoset.intAdd` coincides with `+`. -/
@[simp, grind =] lemma intAdd_parr (x y : ℤ) : intAdd.parr x y = x + y := by
  change -(-x + -y) = x + y
  omega

/-- `StarAutonomousPoset.intAdd` is self-duoidal with `seq = (+)`. -/
theorem intAdd_isDuoidal_self : IsDuoidal intAdd.toPomonoid intAdd.toPomonoid :=
  IsDuoidal.self_of_comm intAdd.toCommPomonoid

/-- The two-element Boolean algebra `Bool` as a finite nontrivial non-mix $*$-autonomous partial
order `(Bool, &&, true, !)`. -/
@[expose]
def boolAnd : StarAutonomousPoset Bool := StarAutonomousPoset.ofBooleanAlgebra Bool

/-- Underlying commutative pomonoid of `StarAutonomousPoset.boolAnd`. -/
@[simp, grind =] lemma boolAnd_toCommPomonoid :
    boolAnd.toCommPomonoid = CommPomonoid.ofInf Bool := rfl

/-- `StarAutonomousPoset.boolAnd` fails `IsMix`. -/
theorem boolAnd_not_isMix : ¬ boolAnd.IsMix := ofBooleanAlgebra_not_isMix Bool

end StarAutonomousPoset

namespace Pomonoid

/-- Composition of monotone maps on `Bool` yields a nontrivial non-commutative pomonoid,
witnessing `Pomonoid ⊋ CommPomonoid`. -/
theorem not_comm_orderHomComp_bool :
    ¬ ∃ C : CommPomonoid (Bool →o Bool), C.toPomonoid = orderHomComp Bool := by
  rintro ⟨C, hC⟩
  let f : Bool →o Bool := OrderHom.const Bool false
  let g : Bool →o Bool := OrderHom.const Bool true
  have h1 : (C.mul f g) false = (C.mul g f) false := congrArg (fun h ↦ h false) (C.mul_comm f g)
  have h2 : ((orderHomComp Bool).mul f g) false = ((orderHomComp Bool).mul g f) false := by
    simpa [hC] using h1
  simp [f, g] at h2

end Pomonoid

namespace IsDuoidal

/-- `Bool` with `(||, false)` duoidal over `(&&, true)` provides a nontrivial duoidal pair with
strictly distinct units `false < true`. -/
private theorem bool_or_and_witness :
    IsDuoidal (Pomonoid.ofSup Bool) (Pomonoid.ofInf Bool) ∧
      (Pomonoid.ofSup Bool).one < (Pomonoid.ofInf Bool).one :=
  ⟨join_duoidal_seq (Pomonoid.ofInf Bool), by decide⟩

/-- The non-commutative composition pomonoid on `Bool →o Bool` is duoidal over pointwise meet
`(⊓, const Bool true)` with distinct units. -/
theorem orderHomComp_duoidal_meet :
    IsDuoidal (Pomonoid.orderHomComp Bool) (Pomonoid.ofInf (Bool →o Bool)) ∧
      (Pomonoid.orderHomComp Bool).one ≠ (Pomonoid.ofInf (Bool →o Bool)).one := by
  refine ⟨seq_duoidal_meet (Pomonoid.orderHomComp Bool), ?_⟩
  intro h
  have h0 : (Pomonoid.orderHomComp Bool).one false = (Pomonoid.ofInf (Bool →o Bool)).one false :=
    congrArg (fun f ↦ f false) h
  simp at h0

end IsDuoidal

end ConcreteModels

end PaperLib
