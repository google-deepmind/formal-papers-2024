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

public import Papers.arxiv_2404_06233.Prerequisites.Order.PartialOrder.Pomonoid.Basic
public import Papers.arxiv_2404_06233.Prerequisites.Order.PartialOrder.Pomonoid.Day
public import Papers.arxiv_2404_06233.Prerequisites.Order.PartialOrder.Pomonoid.ClosedLowerSet
public import Papers.arxiv_2404_06233.Prerequisites.Order.PartialOrder.Pomonoid.Chu
public import Papers.arxiv_2404_06233.Syntax

/-!
# MAV-Algebras, Soundness, MAV-Frames, and the Frame-to-Algebra Construction

This file formalizes Section 3 of Robert Atkey and Wen Kokke, *A Semantic Proof of Generalised
Cut Elimination for Deep Inference* (`arXiv:2404.06233`), building algebraic models of MAV
(MAV-algebras), soundness of symmetric MAV derivations, MAV-frames, the normal proof MAV-frame,
and the three-stage construction of an MAV-algebra from any MAV-frame via $+$-closed lower sets,
Day convolution, and the poset Chu construction.

## Main declarations

- `MavAlgebra`, `MavAlgebra.mkOfDuoidal`: algebraic models of MAV extending $*$-autonomous
  meet-semilattices with mix and a self-dual duoidal `seq` pomonoid, together with the eight
  algebraic consequences (`parrCommPomonoid`, `linear_distrib`, `plus`, `lattice`,
  `mul_plus_distrib`, `inf_parr_distrib`, `seq_duoidal_parr`, `seq_inf_interchange`,
  `plus_seq_interchange`).
- `interp`, `interp_dual`, `interp_congr_equiv`, `interp_mono_context`, `soundness_step`,
  `soundness_derives`, `soundness`: interpretation of MAV structures into any MAV-algebra,
  duality preservation, and soundness of symmetric MAV.
- `MavFrame`, `NMav`, `nmavFrame`: MAV-frames and the normal proof MAV-frame arising as the
  quotient of MAV structures by invertible normal derivations.
- `MavFrame.ModelCarrier`, `MavFrame.toMavAlgebra`, `MavFrame.embed`, `mavFrame_soundness`:
  the Chu / $+$-closed lower-set MAV-algebra construction from an arbitrary MAV-frame, composite
  frame embedding lemmas, and soundness for MAV-frame semantics.
- `chuBoolMixMavAlgebra`, `boolMavFrame`: concrete finite benchmark instances verifying that
  multiplicative, sequential, and lattice operations are genuinely distinct.

## Source correspondence

- MAV-algebras and consequences (`MavAlgebra`, `MavAlgebra.parrCommPomonoid`,
  `MavAlgebra.linear_distrib`, `MavAlgebra.plus`, `MavAlgebra.mul_plus_distrib`,
  `MavAlgebra.inf_parr_distrib`, `MavAlgebra.seq_duoidal_parr`,
  `MavAlgebra.seq_inf_interchange`, `MavAlgebra.plus_seq_interchange`): `mav-semantics.tex`
  (Section 3.2).
- Interpretation, duality, and soundness (`interp`, `interp_dual`, `soundness`):
  `mav-semantics.tex` (Section 3.2).
- MAV-frames and normal proof MAV-frame (`MavFrame`, `NMav`, `nmavFrame`): `mav-semantics.tex`
  (Section 3.3).
- Construction of MAV-algebras from MAV-frames and MAV-frame soundness (`MavFrame.toMavAlgebra`,
  `mavFrame_soundness`): `mav-semantics.tex` (Section 3.4).

## Formalization Notes

- In `mav-semantics.tex` (line 137), item (8) of Proposition `prop:mav-algebra-consequences`
  prints `(w ◁ x) ⊕ (y ◁ z) ≤ (x ⊕ y) ◁ (x ⊕ z)` with `x` in place of `w` in the first
  factor on the right-hand side. The mathematically intended duoidal interchange inequality for
  `⊕` over `◁` is `(w ⊕ y) ◁ (x ⊕ z)`, formalized here as `MavAlgebra.plus_seq_interchange`;
  a formal Lean counterexample to the printed inequality is recorded in `CutElim.lean`.
-/

namespace Papers.arxiv_2404_06233

open PaperLib (Pomonoid CommPomonoid ResiduatedCommPomonoid IsDuoidal StarAutonomousPoset
  ClosedLowerSet ChuPoset)

@[expose] public section

/-! ## MAV-Algebras and Their Algebraic Consequences -/

/-- An *MAV-algebra* is a $*$-autonomous meet-semilattice `(A, ≤, ⊓, mul, one, neg)` satisfying
mix (`neg one = one`) together with a self-dual pomonoid `seq` sharing the unit `one` such that
`mul` is duoidal over `seq`. -/
@[ext]
structure MavAlgebra (A : Type*) [SemilatticeInf A] extends StarAutonomousPoset A where
  /-- Mix condition `neg one = one`. -/
  mix' : toStarAutonomousPoset.IsMix
  /-- Sequential composition pomonoid on `A`. -/
  seq : Pomonoid A
  /-- Sequential unit coincides with the multiplicative unit. -/
  seq_one' : seq.one = one
  /-- Self-duality of sequential composition under linear negation. -/
  seq_selfDual' : ∀ x y : A, neg (seq.mul x y) = seq.mul (neg x) (neg y)
  /-- Duoidal law `(w ◁ x) ⊗ (y ◁ z) ≤ (w ⊗ y) ◁ (x ⊗ z)` (with shared unit). -/
  mul_duoidal_seq' : IsDuoidal toPomonoid seq

namespace MavAlgebra

section BasicAPI

variable {A : Type*} [SemilatticeInf A] (M : MavAlgebra A)

/-- Mix condition `M.toStarAutonomousPoset.IsMix`. -/
lemma mix : M.toStarAutonomousPoset.IsMix := M.mix'

/-- Linear negation fixes the unit `M.one`. -/
@[simp, grind =] lemma neg_one : M.neg M.one = M.one := M.mix'

/-- The unit of `M.seq` coincides with `M.one`. -/
@[simp, grind =] lemma seq_one : M.seq.one = M.one := M.seq_one'

/-- Self-duality of `M.seq.mul` with respect to `M.neg`. -/
@[simp, grind =] lemma seq_selfDual (x y : A) :
    M.neg (M.seq.mul x y) = M.seq.mul (M.neg x) (M.neg y) := M.seq_selfDual' x y

/-- Duoidal relationship `IsDuoidal M.toPomonoid M.seq`. -/
lemma mul_duoidal_seq : IsDuoidal M.toPomonoid M.seq := M.mul_duoidal_seq'

/-- Construct an `MavAlgebra` from a $*$-autonomous meet-semilattice with mix and a self-dual
pomonoid `seq` under `S`, deriving `seq.one = S.one` automatically. -/
def mkOfDuoidal (S : StarAutonomousPoset A) (hmix : S.IsMix) (seq : Pomonoid A)
    (hself : ∀ x y : A, S.neg (seq.mul x y) = seq.mul (S.neg x) (S.neg y))
    (hduoidal : IsDuoidal S.toPomonoid seq) : MavAlgebra A where
  __ := S
  mix' := hmix
  seq := seq
  seq_one' := S.one_eq_of_isDuoidal_of_selfDual hmix seq hduoidal hself
  seq_selfDual' := hself
  mul_duoidal_seq' := hduoidal

/-- Underlying `$*$-autonomous` poset of `MavAlgebra.mkOfDuoidal`. -/
@[simp, grind =] lemma mkOfDuoidal_toStarAutonomousPoset (S : StarAutonomousPoset A)
    (hmix : S.IsMix) (seq : Pomonoid A)
    (hself : ∀ x y : A, S.neg (seq.mul x y) = seq.mul (S.neg x) (S.neg y))
    (hduoidal : IsDuoidal S.toPomonoid seq) :
    (mkOfDuoidal S hmix seq hself hduoidal).toStarAutonomousPoset = S := rfl

/-- Underlying `seq` pomonoid of `MavAlgebra.mkOfDuoidal`. -/
@[simp, grind =] lemma mkOfDuoidal_seq (S : StarAutonomousPoset A) (hmix : S.IsMix)
    (seq : Pomonoid A) (hself : ∀ x y : A, S.neg (seq.mul x y) = seq.mul (S.neg x) (S.neg y))
    (hduoidal : IsDuoidal S.toPomonoid seq) :
    (mkOfDuoidal S hmix seq hself hduoidal).seq = seq := rfl

end BasicAPI

section Consequences

variable {A : Type*} [SemilatticeInf A] (M : MavAlgebra A)

/-- (1) Commutative pomonoid `(M.parr, M.one)` induced by De Morgan duality and mix. -/
def parrCommPomonoid : CommPomonoid A :=
  M.toStarAutonomousPoset.parrCommPomonoid M.mix

/-- Multiplication in `M.parrCommPomonoid` is `M.parr`. -/
@[simp, grind =] lemma parrCommPomonoid_mul (x y : A) :
    M.parrCommPomonoid.mul x y = M.parr x y :=
  M.toStarAutonomousPoset.parrCommPomonoid_mul M.mix x y

/-- Unit in `M.parrCommPomonoid` is `M.one`. -/
@[simp, grind =] lemma parrCommPomonoid_one : M.parrCommPomonoid.one = M.one :=
  M.toStarAutonomousPoset.parrCommPomonoid_one M.mix

/-- Left unit law for `M.parr` with respect to `M.one`. -/
@[simp, grind =] lemma parr_one_left (x : A) : M.parr M.one x = x :=
  M.toStarAutonomousPoset.parr_unit_left M.mix x

/-- Right unit law for `M.parr` with respect to `M.one`. -/
@[simp, grind =] lemma parr_one_right (x : A) : M.parr x M.one = x :=
  M.toStarAutonomousPoset.parr_unit_right M.mix x

/-- Commutativity of `M.parr`. -/
lemma parr_comm (x y : A) : M.parr x y = M.parr y x :=
  M.toStarAutonomousPoset.parr_comm x y

/-- Associativity of `M.parr`. -/
lemma parr_assoc (x y z : A) : M.parr (M.parr x y) z = M.parr x (M.parr y z) :=
  M.toStarAutonomousPoset.parr_assoc x y z

/-- Bimonotonicity of `M.parr`. -/
lemma parr_le_parr {a b c d : A} (hab : a ≤ b) (hcd : c ≤ d) : M.parr a c ≤ M.parr b d :=
  M.toStarAutonomousPoset.parr_le_parr hab hcd

/-- Monotonicity of `M.parr` in the left argument. -/
lemma parr_le_parr_left {a b : A} (h : a ≤ b) (c : A) : M.parr a c ≤ M.parr b c :=
  M.parr_le_parr h le_rfl

/-- Monotonicity of `M.parr` in the right argument. -/
lemma parr_le_parr_right (a : A) {b c : A} (h : b ≤ c) : M.parr a b ≤ M.parr a c :=
  M.parr_le_parr le_rfl h

/-- (2) Linear distributivity `M.mul x (M.parr y z) ≤ M.parr (M.mul x y) z`. -/
theorem linear_distrib (x y z : A) : M.mul x (M.parr y z) ≤ M.parr (M.mul x y) z :=
  M.toStarAutonomousPoset.linear_distrib x y z

/-- Symmetric linear distributivity `M.mul (M.parr x y) z ≤ M.parr x (M.mul y z)`. -/
theorem linear_distrib_right (x y z : A) : M.mul (M.parr x y) z ≤ M.parr x (M.mul y z) :=
  M.toStarAutonomousPoset.linear_distrib_right x y z

/-- Under mix, `M.mul x y ≤ M.parr x y`. -/
theorem mul_le_parr (x y : A) : M.mul x y ≤ M.parr x y :=
  M.toStarAutonomousPoset.mul_le_parr M.mix x y

/-- Interaction axiom inequality `M.one ≤ M.parr x (M.neg x)`. -/
lemma one_le_parr_neg (x : A) : M.one ≤ M.parr x (M.neg x) :=
  M.toStarAutonomousPoset.le_parr_iff_mul_neg_le.mpr (M.mul_one (M.neg x)).le

/-- Co-interaction cut inequality `M.mul x (M.neg x) ≤ M.one`. -/
lemma mul_neg_le_one (x : A) : M.mul x (M.neg x) ≤ M.one := by
  rw [← M.neg_one, M.mul_le_neg_iff]
  simp

/-- (3) Binary join on `A` defined via De Morgan duality: `M.plus x y = M.neg (M.neg x ⊓ M.neg y)`.
-/
def plus (x y : A) : A := M.joinOfMeet x y

/-- Definitional unfolding of `MavAlgebra.plus`. -/
lemma plus_def (x y : A) : M.plus x y = M.neg (M.neg x ⊓ M.neg y) :=
  M.toStarAutonomousPoset.joinOfMeet_def x y

/-- `M.plus x y` is the least upper bound of `{x, y}` in `A`. -/
theorem plus_isLUB (x y : A) : IsLUB ({x, y} : Set A) (M.plus x y) :=
  M.toStarAutonomousPoset.join_of_meet x y

/-- Universal property of `M.plus`: `M.plus x y ≤ z ↔ x ≤ z ∧ y ≤ z`. -/
@[simp, grind =] lemma plus_le_iff {x y z : A} : M.plus x y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  M.toStarAutonomousPoset.joinOfMeet_le_iff

/-- Left injection into `M.plus`. -/
lemma le_plus_left (x y : A) : x ≤ M.plus x y :=
  M.toStarAutonomousPoset.le_joinOfMeet_left x y

/-- Right injection into `M.plus`. -/
lemma le_plus_right (x y : A) : y ≤ M.plus x y :=
  M.toStarAutonomousPoset.le_joinOfMeet_right x y

/-- Introduction rule for `M.plus x y ≤ z`. -/
lemma plus_le {x y z : A} (hx : x ≤ z) (hy : y ≤ z) : M.plus x y ≤ z :=
  M.toStarAutonomousPoset.joinOfMeet_le hx hy

/-- Bimonotonicity of `M.plus`. -/
lemma plus_le_plus {a b c d : A} (hab : a ≤ b) (hcd : c ≤ d) : M.plus a c ≤ M.plus b d :=
  M.plus_le (hab.trans (M.le_plus_left b d)) (hcd.trans (M.le_plus_right b d))

/-- Commutativity of `M.plus`. -/
lemma plus_comm (x y : A) : M.plus x y = M.plus y x :=
  M.toStarAutonomousPoset.joinOfMeet_comm x y

/-- Associativity of `M.plus`. -/
lemma plus_assoc (x y z : A) : M.plus (M.plus x y) z = M.plus x (M.plus y z) :=
  M.toStarAutonomousPoset.joinOfMeet_assoc x y z

/-- De Morgan law turning meets into `M.plus`: `M.neg (x ⊓ y) = M.plus (M.neg x) (M.neg y)`. -/
@[grind =] lemma neg_inf (x y : A) : M.neg (x ⊓ y) = M.plus (M.neg x) (M.neg y) :=
  M.toStarAutonomousPoset.neg_inf_eq_joinOfMeet x y

/-- De Morgan law turning `M.plus` into meets: `M.neg (M.plus x y) = M.neg x ⊓ M.neg y`. -/
@[simp, grind =] lemma neg_plus (x y : A) : M.neg (M.plus x y) = M.neg x ⊓ M.neg y :=
  M.toStarAutonomousPoset.neg_joinOfMeet x y

/-- Lattice structure on `A` with join given by `M.plus`. -/
@[instance_reducible]
def lattice : Lattice A := M.toStarAutonomousPoset.latticeOfSemilatticeInf

/-- Binary join in `M.lattice` coincides with `M.plus`. -/
lemma lattice_sup (x y : A) : @Max.max A M.lattice.toMax x y = M.plus x y := rfl

/-- (4) Multiplicative conjunction distributes over `M.plus` on the left. -/
theorem mul_plus_distrib (x y z : A) : M.mul x (M.plus y z) = M.plus (M.mul x y) (M.mul x z) :=
  M.toStarAutonomousPoset.mul_join_distrib x y z

/-- Multiplicative conjunction distributes over `M.plus` on the right. -/
theorem plus_mul_distrib (x y z : A) : M.mul (M.plus x y) z = M.plus (M.mul x z) (M.mul y z) :=
  M.toStarAutonomousPoset.join_mul_distrib x y z

/-- (5) Binary meets distribute over `M.parr` on the left. -/
theorem inf_parr_distrib (x y z : A) : M.parr x z ⊓ M.parr y z = M.parr (x ⊓ y) z :=
  M.toStarAutonomousPoset.meet_parr_distrib x y z

/-- Binary meets distribute over `M.parr` on the right. -/
theorem parr_inf_distrib (x y z : A) : M.parr x y ⊓ M.parr x z = M.parr x (y ⊓ z) :=
  M.toStarAutonomousPoset.parr_meet_distrib x y z

/-- (6) `M.seq` is duoidal over `M.parrCommPomonoid.toPomonoid`. -/
theorem seq_duoidal_parr : IsDuoidal M.seq M.parrCommPomonoid.toPomonoid :=
  M.toStarAutonomousPoset.seq_duoidal_parr M.mix M.seq M.mul_duoidal_seq M.seq_selfDual

/-- Explicit interchange inequality `(w ⅋ x) ◁ (y ⅋ z) ≤ (w ◁ y) ⅋ (x ◁ z)`. -/
theorem seq_parr_interchange (w x y z : A) :
    M.seq.mul (M.parr w x) (M.parr y z) ≤ M.parr (M.seq.mul w y) (M.seq.mul x z) :=
  M.seq_duoidal_parr.interchange w x y z

/-- (7) Meet-interchange inequality `(w ⊓ x) ◁ (y ⊓ z) ≤ (w ◁ y) ⊓ (x ◁ z)`. -/
theorem seq_inf_interchange (w x y z : A) :
    M.seq.mul (w ⊓ x) (y ⊓ z) ≤ M.seq.mul w y ⊓ M.seq.mul x z :=
  IsDuoidal.mul_inf_interchange M.seq w x y z

/-- (8) Join-interchange inequality `(w ◁ x) ⊕ (y ◁ z) ≤ (w ⊕ y) ◁ (x ⊕ z)`. -/
theorem plus_seq_interchange (w x y z : A) :
    M.plus (M.seq.mul w x) (M.seq.mul y z) ≤ M.seq.mul (M.plus w y) (M.plus x z) :=
  M.toStarAutonomousPoset.joinOfMeet_duoidal_interchange M.seq w x y z

end Consequences

end MavAlgebra

/-! ## Interpretation, Duality, and Soundness -/

section InterpretationAndSoundness

/-- Denotational interpretation of MAV structures into an MAV-algebra `M` under an atomic
valuation `V : α → A`. -/
def interp {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A) : MavStructure α → A
  | .pos a => V a
  | .neg a => M.neg (V a)
  | .unit => M.one
  | .seq P Q => M.seq.mul (interp M V P) (interp M V Q)
  | .tens P Q => M.mul (interp M V P) (interp M V Q)
  | .parr P Q => M.parr (interp M V P) (interp M V Q)
  | .wth P Q => interp M V P ⊓ interp M V Q
  | .plus P Q => M.plus (interp M V P) (interp M V Q)

/-- Interpretation of a positive atom. -/
@[simp, grind =] lemma interp_pos {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) (a : α) : interp M V (.pos a) = V a := rfl

/-- Interpretation of a negative atom. -/
@[simp, grind =] lemma interp_neg {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) (a : α) : interp M V (.neg a) = M.neg (V a) := rfl

/-- Interpretation of the unit structure. -/
@[simp, grind =] lemma interp_unit {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) : interp M V .unit = M.one := rfl

/-- Interpretation of `seq`. -/
@[simp, grind =] lemma interp_seq {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) (P Q : MavStructure α) :
    interp M V (.seq P Q) = M.seq.mul (interp M V P) (interp M V Q) := rfl

/-- Interpretation of `tens`. -/
@[simp, grind =] lemma interp_tens {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) (P Q : MavStructure α) :
    interp M V (.tens P Q) = M.mul (interp M V P) (interp M V Q) := rfl

/-- Interpretation of `parr`. -/
@[simp, grind =] lemma interp_parr {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) (P Q : MavStructure α) :
    interp M V (.parr P Q) = M.parr (interp M V P) (interp M V Q) := rfl

/-- Interpretation of `wth`. -/
@[simp, grind =] lemma interp_wth {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) (P Q : MavStructure α) :
    interp M V (.wth P Q) = interp M V P ⊓ interp M V Q := rfl

/-- Interpretation of `plus`. -/
@[simp, grind =] lemma interp_plus {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A)
    (V : α → A) (P Q : MavStructure α) :
    interp M V (.plus P Q) = M.plus (interp M V P) (interp M V Q) := rfl

/-- Syntactic duality commutes with MAV-algebra interpretation. -/
@[grind =] theorem interp_dual {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A)
    (P : MavStructure α) : interp M V P.dual = M.neg (interp M V P) := by
  induction P with
  | pos a => rfl
  | neg a => simp [M.neg_neg]
  | unit => simp
  | seq P Q ihP ihQ => simp [ihP, ihQ]
  | tens P Q ihP ihQ => simp [ihP, ihQ, M.neg_mul]
  | parr P Q ihP ihQ => simp [ihP, ihQ, M.neg_parr]
  | wth P Q ihP ihQ => simp [ihP, ihQ, M.neg_inf]
  | plus P Q ihP ihQ => simp [ihP, ihQ]

/-- Structural equivalence `Equiv` is respected by MAV-algebra interpretation. -/
theorem interp_congr_equiv {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A)
    {P Q : MavStructure α} (h : Equiv P Q) : interp M V P = interp M V Q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tens_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | parr_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | wth_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | plus_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | seq_runit _ => rw [interp_seq, interp_unit, ← M.seq_one, M.seq.mul_one]
  | seq_lunit _ => rw [interp_seq, interp_unit, ← M.seq_one, M.seq.one_mul]
  | seq_assoc _ _ _ => simp [M.seq.mul_assoc]
  | tens_unit _ => simp [M.mul_one]
  | tens_comm _ _ => simp [M.mul_comm]
  | tens_assoc _ _ _ => simp [M.mul_assoc]
  | parr_unit _ => simp [M.parr_one_right]
  | parr_comm _ _ => simp [M.parr_comm]
  | parr_assoc _ _ _ => simp [M.parr_assoc]

/-- One-hole context plugging is monotone under MAV-algebra interpretation. -/
theorem interp_mono_context {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A)
    (C : MavContext α) {P Q : MavStructure α} (h : interp M V P ≤ interp M V Q) :
    interp M V (C.plug P) ≤ interp M V (C.plug Q) := by
  induction C with
  | hole => exact h
  | seqL _ _ ih => exact M.seq.mul_le_mul_left ih _
  | seqR _ _ ih => exact M.seq.mul_le_mul_right _ ih
  | tensL _ _ ih => exact M.mul_le_mul_left ih _
  | tensR _ _ ih => exact M.mul_le_mul_right _ ih
  | parrL _ _ ih => exact M.parr_le_parr_left ih _
  | parrR _ _ ih => exact M.parr_le_parr_right _ ih
  | wthL _ _ ih => exact inf_le_inf_right _ ih
  | wthR _ _ ih => exact inf_le_inf_left _ ih
  | plusL _ _ ih => exact M.plus_le_plus ih le_rfl
  | plusR _ _ ih => exact M.plus_le_plus le_rfl ih

/-- Single-step soundness of symmetric MAV (reversing the rewrite arrow). -/
theorem soundness_step {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A)
    {P Q : MavStructure α} (h : Step P Q) : interp M V Q ≤ interp M V P := by
  induction h with
  | interact P =>
    simpa [interp_dual] using M.one_le_parr_neg (interp M V P)
  | switch P Q R => exact M.linear_distrib _ _ _
  | tidy => exact le_inf le_rfl le_rfl
  | sequence P Q R S => exact M.seq_parr_interchange _ _ _ _
  | left P Q => exact M.le_plus_left _ _
  | right P Q => exact M.le_plus_right _ _
  | external P Q R => exact (M.inf_parr_distrib _ _ _).le
  | medial P Q R S => exact M.seq_inf_interchange _ _ _ _
  | coInteract P =>
    simpa [interp_dual] using M.mul_neg_le_one (interp M V P)
  | coTidy => exact M.plus_le le_rfl le_rfl
  | coSequence P Q R S => exact M.mul_duoidal_seq.interchange _ _ _ _
  | coLeft P Q => exact inf_le_left
  | coRight P Q => exact inf_le_right
  | coExternal P Q R => exact (M.plus_mul_distrib _ _ _).le
  | coMedial P Q R S => exact M.plus_seq_interchange _ _ _ _
  | mono C _ ih => exact interp_mono_context M V C ih

/-- Multi-step soundness of symmetric MAV derivations. -/
theorem soundness_derives {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A)
    {P Q : MavStructure α} (h : Derives P Q) : interp M V Q ≤ interp M V P := by
  induction h with
  | refl _ => exact le_rfl
  | of_step s => exact soundness_step M V s
  | of_equiv e => exact (interp_congr_equiv M V e).ge
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- Soundness of MAV with respect to MAV-algebras: any provable structure `P` satisfies
`M.one ≤ interp M V P`. -/
theorem soundness {α A : Type*} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A)
    {P : MavStructure α} (h : Derives P .unit) : M.one ≤ interp M V P :=
  (interp_unit M V).symm.le.trans (soundness_derives M V h)

end InterpretationAndSoundness

/-! ## MAV-Frames -/

/-- An *MAV-frame* on a partial order `F` consists of a commutative pomonoid `(parr, i)`, a
pomonoid `(seq, i)` with the same unit, and a monotone binary operation `add` satisfying
interchange of `parr` over `seq`, distributivity of `parr` over `add`, interchange of `add` over
`seq`, and `add i i ≤ i`. -/
@[ext]
structure MavFrame (F : Type*) [PartialOrder F] where
  /-- Commutative parallel composition pomonoid `(⅋, i)`. -/
  parr : CommPomonoid F
  /-- Non-commutative sequential composition pomonoid `(◁, i)`. -/
  seq : Pomonoid F
  /-- Additive choice operation `+` on `F`. -/
  add : F → F → F
  /-- Bimonotonicity of `add`. -/
  add_le_add' : ∀ {a b c d : F}, a ≤ b → c ≤ d → add a c ≤ add b d
  /-- Common unit `seq.one = parr.one`. -/
  seq_one_eq' : seq.one = parr.one
  /-- Duoidal interchange of `parr` over `seq`. -/
  parr_duoidal_seq_interchange' :
    ∀ w x y z : F, parr.mul (seq.mul w x) (seq.mul y z) ≤ seq.mul (parr.mul w y) (parr.mul x z)
  /-- Distributivity of `parr` over `add` on the left. -/
  add_parr_distrib' :
    ∀ x y z : F, parr.mul (add x y) z ≤ add (parr.mul x z) (parr.mul y z)
  /-- Duoidal interchange of `add` over `seq`. -/
  add_seq_interchange' :
    ∀ w x y z : F, add (seq.mul w x) (seq.mul y z) ≤ seq.mul (add w y) (add x z)
  /-- Sub-idempotence of the unit under `add`: `add parr.one parr.one ≤ parr.one`. -/
  add_one_le' : add parr.one parr.one ≤ parr.one

namespace MavFrame

variable {F : Type*} [PartialOrder F] (M : MavFrame F)

/-- Bimonotonicity of `M.add`. -/
lemma add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) : M.add a c ≤ M.add b d :=
  M.add_le_add' hab hcd

/-- Left monotonicity of `M.add`. -/
lemma add_le_add_left {a b : F} (h : a ≤ b) (c : F) : M.add a c ≤ M.add b c :=
  M.add_le_add h le_rfl

/-- Right monotonicity of `M.add`. -/
lemma add_le_add_right (a : F) {b c : F} (h : b ≤ c) : M.add a b ≤ M.add a c :=
  M.add_le_add le_rfl h

/-- Common-unit identity `M.seq.one = M.parr.one`. -/
@[grind =] lemma seq_one_eq : M.seq.one = M.parr.one := M.seq_one_eq'

/-- Interchange of `M.parr` over `M.seq`. -/
lemma parr_duoidal_seq_interchange (w x y z : F) :
    M.parr.mul (M.seq.mul w x) (M.seq.mul y z) ≤
      M.seq.mul (M.parr.mul w y) (M.parr.mul x z) :=
  M.parr_duoidal_seq_interchange' w x y z

/-- Distributivity of `M.parr` over `M.add`. -/
lemma add_parr_distrib (x y z : F) :
    M.parr.mul (M.add x y) z ≤ M.add (M.parr.mul x z) (M.parr.mul y z) :=
  M.add_parr_distrib' x y z

/-- Interchange of `M.add` over `M.seq`. -/
lemma add_seq_interchange (w x y z : F) :
    M.add (M.seq.mul w x) (M.seq.mul y z) ≤ M.seq.mul (M.add w y) (M.add x z) :=
  M.add_seq_interchange' w x y z

/-- Unit closure `M.add M.parr.one M.parr.one ≤ M.parr.one`. -/
lemma add_one_le : M.add M.parr.one M.parr.one ≤ M.parr.one := M.add_one_le'

/-- Duoidal relationship `IsDuoidal M.parr.toPomonoid M.seq` in an MAV-frame. -/
theorem parr_duoidal_seq : IsDuoidal M.parr.toPomonoid M.seq :=
  IsDuoidal.of_common_unit M.seq_one_eq.symm M.parr_duoidal_seq_interchange

/-- Unit closure formulated on `M.seq.one`: `M.add M.seq.one M.seq.one ≤ M.seq.one`. -/
lemma add_seq_one_le : M.add M.seq.one M.seq.one ≤ M.seq.one := by
  rw [M.seq_one_eq]
  exact M.add_one_le

end MavFrame

/-! ## The Normal Proof MAV-Frame -/

/-- Carrier of the normal proof MAV-frame: MAV structures over `α` quotiented by invertible
normal derivations `NormalInvDerives`. -/
def NMav (α : Type*) : Type _ := Quotient (NormalInvDerives.setoid α)

namespace NMav

/-- Canonical quotient projection from `MavStructure α` to `NMav α`. -/
def mk {α : Type*} (P : MavStructure α) : NMav α :=
  Quotient.mk (NormalInvDerives.setoid α) P

/-- Induction principle on `NMav α` via `NMav.mk`. -/
lemma ind {α : Type*} {motive : NMav α → Prop} (h : ∀ P : MavStructure α, motive (mk P))
    (x : NMav α) : motive x :=
  Quotient.ind h x

/-- Surjectivity of `NMav.mk`. -/
lemma mk_surjective (α : Type*) : Function.Surjective (mk (α := α)) :=
  Quotient.mk_surjective

/-- Quotient equality on `NMav α` reduces to `NormalInvDerives`. -/
@[simp, grind =] lemma mk_eq_mk {α : Type*} {P Q : MavStructure α} :
    mk P = mk Q ↔ NormalInvDerives P Q :=
  Quotient.eq

/-- The unit structure provides the default inhabitant of `NMav α`. -/
instance (α : Type*) : Inhabited (NMav α) := ⟨mk .unit⟩

/-- Partial order relation on `NMav α` induced by `NormalDerives`. -/
instance instLE (α : Type*) : LE (NMav α) where
  le := Quotient.lift₂ NormalDerives fun _ _ _ _ hP hQ ↦
    propext (NormalDerives.congr_iff hP hQ)

/-- Partial order structure on `NMav α`. -/
instance instPartialOrder (α : Type*) : PartialOrder (NMav α) where
  le := (· ≤ ·)
  le_refl := ind fun P ↦ NormalDerives.refl P
  le_trans := ind fun _ ↦ ind fun _ ↦ ind fun _ h₁ h₂ ↦ NormalDerives.trans h₁ h₂
  le_antisymm := ind fun _ ↦ ind fun _ hPQ hQP ↦ Quotient.sound ⟨hPQ, hQP⟩

/-- Definitional characterization of `≤` on representatives of `NMav α`. -/
lemma le_def {α : Type*} (P Q : MavStructure α) : mk P ≤ mk Q ↔ NormalDerives P Q := Iff.rfl

/-- Characterization of `NMav.mk P ≤ NMav.mk Q` as `NormalDerives P Q`. -/
@[simp, grind =] lemma mk_le_mk {α : Type*} (P Q : MavStructure α) :
    mk P ≤ mk Q ↔ NormalDerives P Q := Iff.rfl

end NMav

/-- The *normal proof MAV-frame* on `NMav α`, with `parr` from `.parr`, `seq` from `.seq`,
unit `NMav.mk .unit`, and `add` from `.wth`. -/
def nmavFrame (α : Type*) : MavFrame (NMav α) where
  parr :=
    { mul := Quotient.lift₂ (fun P Q ↦ NMav.mk (.parr P Q))
        fun _ _ _ _ hP hQ ↦ Quotient.sound (NormalInvDerives.parr_congr hP hQ)
      one := NMav.mk .unit
      mul_assoc' := NMav.ind fun P ↦ NMav.ind fun Q ↦ NMav.ind fun R ↦
        Quotient.sound (Equiv.parr_assoc_symm P Q R).toNormalInvDerives
      one_mul' := NMav.ind fun P ↦ Quotient.sound (Equiv.parr_lunit P).toNormalInvDerives
      mul_one' := NMav.ind fun P ↦ Quotient.sound (Equiv.parr_runit P).toNormalInvDerives
      mul_le_mul' := fun {a b c d} ↦ by
        induction a using NMav.ind
        induction b using NMav.ind
        induction c using NMav.ind
        induction d using NMav.ind
        exact NormalDerives.parr_mono
      mul_comm' := NMav.ind fun P ↦ NMav.ind fun Q ↦
        Quotient.sound (Equiv.parr_comm P Q).toNormalInvDerives }
  seq :=
    { mul := Quotient.lift₂ (fun P Q ↦ NMav.mk (.seq P Q))
        fun _ _ _ _ hP hQ ↦ Quotient.sound (NormalInvDerives.seq_congr hP hQ)
      one := NMav.mk .unit
      mul_assoc' := NMav.ind fun P ↦ NMav.ind fun Q ↦ NMav.ind fun R ↦
        Quotient.sound (Equiv.seq_assoc_symm P Q R).toNormalInvDerives
      one_mul' := NMav.ind fun P ↦ Quotient.sound (Equiv.seq_lunit P).toNormalInvDerives
      mul_one' := NMav.ind fun P ↦ Quotient.sound (Equiv.seq_runit P).toNormalInvDerives
      mul_le_mul' := fun {a b c d} ↦ by
        induction a using NMav.ind
        induction b using NMav.ind
        induction c using NMav.ind
        induction d using NMav.ind
        exact NormalDerives.seq_mono }
  add := Quotient.lift₂ (fun P Q ↦ NMav.mk (.wth P Q))
    fun _ _ _ _ hP hQ ↦ Quotient.sound (NormalInvDerives.wth_congr hP hQ)
  add_le_add' := fun {a b c d} ↦ by
    induction a using NMav.ind
    induction b using NMav.ind
    induction c using NMav.ind
    induction d using NMav.ind
    exact NormalDerives.wth_mono
  seq_one_eq' := rfl
  parr_duoidal_seq_interchange' := NMav.ind fun P ↦ NMav.ind fun Q ↦ NMav.ind fun R ↦
    NMav.ind fun S ↦ NormalDerives.sequence P Q R S
  add_parr_distrib' := NMav.ind fun P ↦ NMav.ind fun Q ↦ NMav.ind fun R ↦
    NormalDerives.external P Q R
  add_seq_interchange' := NMav.ind fun P ↦ NMav.ind fun Q ↦ NMav.ind fun R ↦ NMav.ind fun S ↦
    NormalDerives.medial P Q R S
  add_one_le' := NormalDerives.tidy

namespace NMav

/-- Evaluation of `(nmavFrame α).parr.mul` on representatives. -/
@[simp, grind =] lemma parr_mk {α : Type*} (P Q : MavStructure α) :
    (nmavFrame α).parr.mul (mk P) (mk Q) = mk (.parr P Q) := rfl

/-- Evaluation of `(nmavFrame α).seq.mul` on representatives. -/
@[simp, grind =] lemma seq_mk {α : Type*} (P Q : MavStructure α) :
    (nmavFrame α).seq.mul (mk P) (mk Q) = mk (.seq P Q) := rfl

/-- Evaluation of `(nmavFrame α).add` on representatives. -/
@[simp, grind =] lemma add_mk {α : Type*} (P Q : MavStructure α) :
    (nmavFrame α).add (mk P) (mk Q) = mk (.wth P Q) := rfl

/-- Evaluation of `(nmavFrame α).parr.one`. -/
@[simp, grind =] lemma one_eq {α : Type*} :
    (nmavFrame α).parr.one = mk (.unit : MavStructure α) := rfl

/-- Evaluation of `(nmavFrame α).seq.one`. -/
@[simp, grind =] lemma seq_one_eq {α : Type*} :
    (nmavFrame α).seq.one = mk (.unit : MavStructure α) := rfl

end NMav

/-! ## Constructing MAV-Algebras from MAV-Frames -/

namespace MavFrame

section FrameToAlgebra

variable {α : Type*} [PartialOrder α] (F : MavFrame α)

/-- Residuated commutative Day pomonoid on `ClosedLowerSet F.add` lifted from `F.parr`. -/
def closedDay : ResiduatedCommPomonoid (ClosedLowerSet F.add) :=
  ClosedLowerSet.distribDayResiduated F.add_le_add F.parr F.add_parr_distrib

/-- Lifted duoidal Day pomonoid on `ClosedLowerSet F.add` lifted from `F.seq`. -/
def closedSeq : Pomonoid (ClosedLowerSet F.add) :=
  ClosedLowerSet.duoidalDay F.add_le_add F.seq F.add_seq_interchange F.add_seq_one_le

/-- Unit `ClosedDay I` in `ClosedLowerSet F.add`. -/
def closedOne : ClosedLowerSet F.add := F.closedDay.one

/-- Complete lattice structure on `ClosedLowerSet F.add`. -/
@[instance_reducible]
def closedCompleteLattice : CompleteLattice (ClosedLowerSet F.add) :=
  ClosedLowerSet.completeLattice F.add_le_add

/-- Multiplication in `F.closedDay` agrees with `ClosedLowerSet.dayMul`. -/
lemma closedDay_mul (A B : ClosedLowerSet F.add) :
    F.closedDay.mul A B = ClosedLowerSet.dayMul F.add_le_add F.parr A B := rfl

/-- Unit in `F.closedDay` agrees with `ClosedLowerSet.dayOne`. -/
lemma closedDay_one : F.closedDay.one = ClosedLowerSet.dayOne F.add_le_add F.parr := rfl

/-- Residual in `F.closedDay` agrees with `ClosedLowerSet.dayHimp`. -/
lemma closedDay_himp (A B : ClosedLowerSet F.add) :
    F.closedDay.himp A B = ClosedLowerSet.dayHimp F.parr F.add_parr_distrib A B := rfl

/-- Multiplication in `F.closedSeq` agrees with `ClosedLowerSet.duoidalDayMul`. -/
lemma closedSeq_mul (A B : ClosedLowerSet F.add) :
    F.closedSeq.mul A B =
      ClosedLowerSet.duoidalDayMul F.add_le_add F.seq F.add_seq_interchange A B := rfl

/-- Unit in `F.closedSeq` agrees with `ClosedLowerSet.duoidalDayOne`. -/
lemma closedSeq_one :
    F.closedSeq.one = ClosedLowerSet.duoidalDayOne F.add_le_add F.seq F.add_seq_one_le := rfl

/-- Unit of `F.closedSeq` coincides with `F.closedOne`. -/
lemma closedSeq_one_eq_closedOne : F.closedSeq.one = F.closedOne :=
  (ClosedLowerSet.dayOne_eq_duoidalDayOne F.add_le_add F.seq_one_eq.symm F.add_seq_one_le).symm

/-- `F.closedDay` is duoidal over `F.closedSeq` on `ClosedLowerSet F.add`. -/
theorem isDuoidal_closedDay_closedSeq :
    IsDuoidal F.closedDay.toPomonoid F.closedSeq :=
  ClosedLowerSet.isDuoidal_distribDay_duoidalDay F.add_le_add F.parr_duoidal_seq
    F.add_parr_distrib F.add_seq_interchange F.add_seq_one_le

/-- Because `F.add F.parr.one F.parr.one ≤ F.parr.one`, `F.closedOne` has underlying lower set
`LowerSet.Iic F.parr.one`. -/
theorem toLowerSet_closedOne : F.closedOne.toLowerSet = LowerSet.Iic F.parr.one := by
  have h1 : F.closedOne = ClosedLowerSet.eta F.add_le_add F.parr.one :=
    (ClosedLowerSet.eta_distribDay_one F.add_le_add F.parr F.add_parr_distrib).symm
  rw [h1]
  exact ClosedLowerSet.toLowerSet_eta_of_op_self_le F.add_le_add F.add_one_le

/-- Membership in `F.closedOne` reduces directly to `z ≤ F.parr.one`. -/
@[simp, grind =] lemma mem_closedOne {z : α} : z ∈ F.closedOne ↔ z ≤ F.parr.one := by
  rw [← ClosedLowerSet.mem_toLowerSet, F.toLowerSet_closedOne, LowerSet.mem_Iic_iff]

/-- Carrier type `Chu(ClosedLowerSet F, closedOne)` of the MAV-algebra built from `F`. -/
abbrev ModelCarrier : Type _ := ChuPoset F.closedDay F.closedOne

/-- Lattice structure on `F.ModelCarrier` induced by `F.closedCompleteLattice`. -/
instance modelLattice : Lattice (ChuPoset F.closedDay F.closedOne) :=
  @ChuPoset.instLattice _ F.closedCompleteLattice.toLattice F.closedDay F.closedOne

/-- Meet-semilattice structure on `F.ModelCarrier` underlying `F.toMavAlgebra`. -/
@[instance_reducible]
def modelSemilatticeInf : SemilatticeInf (ChuPoset F.closedDay F.closedOne) :=
  F.modelLattice.toSemilatticeInf

/-- Binary meet in `ChuPoset F.closedDay F.closedOne` has positive coordinate `a.pos ⊓ b.pos`. -/
@[simp, grind =] lemma modelSemilatticeInf_inf_pos (a b : ChuPoset F.closedDay F.closedOne) :
    (a ⊓ b).pos = a.pos ⊓ b.pos := by
  let _ := F.closedCompleteLattice.toLattice
  exact ChuPoset.inf_pos a b

/-- Binary meet in `ChuPoset F.closedDay F.closedOne` has negative coordinate
`ClosedLowerSet.sup F.add_le_add a.neg b.neg`. -/
@[simp, grind =] lemma modelSemilatticeInf_inf_neg (a b : ChuPoset F.closedDay F.closedOne) :
    (a ⊓ b).neg = ClosedLowerSet.sup F.add_le_add a.neg b.neg := by
  let _ := F.closedCompleteLattice.toLattice
  exact ChuPoset.inf_neg a b

/-- Every MAV-frame `F` yields an MAV-algebra on `ChuPoset F.closedDay F.closedOne`. -/
def toMavAlgebra : @MavAlgebra (ChuPoset F.closedDay F.closedOne) F.modelSemilatticeInf :=
  @MavAlgebra.mkOfDuoidal _ F.modelSemilatticeInf
    (ChuPoset.starAutonomousPoset F.closedDay F.closedOne)
    (ChuPoset.isMix_self F.closedDay)
    (ChuPoset.liftPomonoidSelf F.closedDay F.closedSeq
      F.isDuoidal_closedDay_closedSeq F.closedSeq_one_eq_closedOne)
    (ChuPoset.liftPomonoidSelf_selfDual F.closedDay F.closedSeq
      F.isDuoidal_closedDay_closedSeq F.closedSeq_one_eq_closedOne)
    (ChuPoset.isDuoidal_liftPomonoidSelf F.closedDay F.closedSeq
      F.isDuoidal_closedDay_closedSeq F.closedSeq_one_eq_closedOne)

/-- Underlying `$*$-autonomous` poset of `F.toMavAlgebra`. -/
lemma toMavAlgebra_toStarAutonomousPoset :
    F.toMavAlgebra.toStarAutonomousPoset =
      ChuPoset.starAutonomousPoset F.closedDay F.closedOne :=
  MavAlgebra.mkOfDuoidal_toStarAutonomousPoset _ _ _ _ _

/-- Underlying `seq` pomonoid of `F.toMavAlgebra`. -/
lemma toMavAlgebra_seq :
    F.toMavAlgebra.seq =
      ChuPoset.liftPomonoidSelf F.closedDay F.closedSeq
        F.isDuoidal_closedDay_closedSeq F.closedSeq_one_eq_closedOne :=
  MavAlgebra.mkOfDuoidal_seq _ _ _ _ _

/-- Positive coordinate of `F.toMavAlgebra.one`. -/
@[simp, grind =] lemma toMavAlgebra_one_pos : F.toMavAlgebra.one.pos = F.closedOne := by
  rw [F.toMavAlgebra_toStarAutonomousPoset, ChuPoset.starAutonomousPoset_one,
    ChuPoset.one_pos]
  rfl

/-- Negative coordinate of `F.toMavAlgebra.one`. -/
@[simp, grind =] lemma toMavAlgebra_one_neg : F.toMavAlgebra.one.neg = F.closedOne := by
  rw [F.toMavAlgebra_toStarAutonomousPoset, ChuPoset.starAutonomousPoset_one,
    ChuPoset.one_neg]

/-- Positive coordinate of `F.toMavAlgebra.neg a`. -/
@[simp, grind =] lemma toMavAlgebra_neg_pos (a : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.neg a).pos = a.neg := by
  rw [F.toMavAlgebra_toStarAutonomousPoset, ChuPoset.starAutonomousPoset_neg, ChuPoset.perp_pos]

/-- Negative coordinate of `F.toMavAlgebra.neg a`. -/
@[simp, grind =] lemma toMavAlgebra_neg_neg (a : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.neg a).neg = a.pos := by
  rw [F.toMavAlgebra_toStarAutonomousPoset, ChuPoset.starAutonomousPoset_neg, ChuPoset.perp_neg]

/-- Positive coordinate of `F.toMavAlgebra.mul a b`. -/
@[simp, grind =] lemma toMavAlgebra_mul_pos (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.mul a b).pos = F.closedDay.mul a.pos b.pos := by
  rw [F.toMavAlgebra_toStarAutonomousPoset, ChuPoset.starAutonomousPoset_mul, ChuPoset.tensor_pos]

/-- Negative coordinate of `F.toMavAlgebra.mul a b`. -/
@[simp, grind =] lemma toMavAlgebra_mul_neg (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.mul a b).neg =
      F.closedDay.himp b.pos a.neg ⊓ F.closedDay.himp a.pos b.neg := by
  rw [F.toMavAlgebra_toStarAutonomousPoset, ChuPoset.starAutonomousPoset_mul, ChuPoset.tensor_neg]

/-- Positive coordinate of `F.toMavAlgebra.parr a b`. -/
@[simp, grind =] lemma toMavAlgebra_parr_pos (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.parr a b).pos =
      F.closedDay.himp b.neg a.pos ⊓ F.closedDay.himp a.neg b.pos :=
  ChuPoset.parr_pos a b

/-- Negative coordinate of `F.toMavAlgebra.parr a b`. -/
@[simp, grind =] lemma toMavAlgebra_parr_neg (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.parr a b).neg = F.closedDay.mul a.neg b.neg :=
  ChuPoset.parr_neg a b

/-- Positive coordinate of `F.toMavAlgebra.seq.mul a b`. -/
@[simp, grind =] lemma toMavAlgebra_seq_pos (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.seq.mul a b).pos = F.closedSeq.mul a.pos b.pos := by
  rw [F.toMavAlgebra_seq]
  exact ChuPoset.liftPomonoidSelf_mul_pos _ _ _ _ a b

/-- Negative coordinate of `F.toMavAlgebra.seq.mul a b`. -/
@[simp, grind =] lemma toMavAlgebra_seq_neg (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.seq.mul a b).neg = F.closedSeq.mul a.neg b.neg := by
  rw [F.toMavAlgebra_seq]
  exact ChuPoset.liftPomonoidSelf_mul_neg _ _ _ _ a b

/-- Positive coordinate of `F.toMavAlgebra.plus a b`. -/
@[simp, grind =] lemma toMavAlgebra_plus_pos (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.plus a b).pos = ClosedLowerSet.sup F.add_le_add a.pos b.pos := by
  let _ := F.closedCompleteLattice.toLattice
  change ((ChuPoset.starAutonomousPoset F.closedDay F.closedOne).joinOfMeet a b).pos =
    ClosedLowerSet.sup F.add_le_add a.pos b.pos
  rw [ChuPoset.joinOfMeet_eq_sup, ChuPoset.sup_pos, ClosedLowerSet.completeLattice_sup]

/-- Negative coordinate of `F.toMavAlgebra.plus a b`. -/
@[simp, grind =] lemma toMavAlgebra_plus_neg (a b : ChuPoset F.closedDay F.closedOne) :
    (F.toMavAlgebra.plus a b).neg = a.neg ⊓ b.neg := by
  let _ := F.closedCompleteLattice.toLattice
  change ((ChuPoset.starAutonomousPoset F.closedDay F.closedOne).joinOfMeet a b).neg =
    a.neg ⊓ b.neg
  rw [ChuPoset.joinOfMeet_eq_sup, ChuPoset.sup_neg]

/-- Composite embedding `x ↦ η^c(η^+(x))` from an MAV-frame `F` into `ChuPoset F.closedDay
F.closedOne`. -/
def embed (x : α) : ChuPoset F.closedDay F.closedOne :=
  ChuPoset.eta F.closedDay F.closedOne (ClosedLowerSet.eta F.add_le_add x)

/-- Definitional presentation of `MavFrame.embed`. -/
lemma embed_def (x : α) :
    F.embed x = ChuPoset.eta F.closedDay F.closedOne (ClosedLowerSet.eta F.add_le_add x) := rfl

/-- Positive coordinate of `F.embed x`. -/
@[simp, grind =] lemma embed_pos (x : α) :
    (F.embed x).pos = ClosedLowerSet.eta F.add_le_add x := rfl

/-- Negative coordinate of `F.embed x`. -/
@[simp, grind =] lemma embed_neg (x : α) :
    (F.embed x).neg = F.closedDay.himp (ClosedLowerSet.eta F.add_le_add x) F.closedOne := rfl

/-- Monotonicity of `MavFrame.embed`. -/
theorem embed_mono : Monotone F.embed :=
  (ChuPoset.eta F.closedDay F.closedOne).monotone.comp (ClosedLowerSet.eta_mono F.add_le_add)

/-- `MavFrame.embed` strictly maps `F.parr.mul` to `F.toMavAlgebra.mul`. -/
theorem embed_parr (x y : α) :
    F.embed (F.parr.mul x y) = F.toMavAlgebra.mul (F.embed x) (F.embed y) := by
  rw [embed_def, ClosedLowerSet.eta_distribDay_mul F.add_le_add F.parr F.add_parr_distrib]
  exact ChuPoset.eta_mul F.closedDay F.closedOne
    (ClosedLowerSet.eta F.add_le_add x) (ClosedLowerSet.eta F.add_le_add y)

/-- `MavFrame.embed` strictly preserves the unit `F.parr.one`. -/
theorem embed_one : F.embed F.parr.one = F.toMavAlgebra.one := by
  rw [embed_def, ClosedLowerSet.eta_distribDay_one F.add_le_add F.parr F.add_parr_distrib]
  exact ChuPoset.eta_one F.closedDay F.closedOne

/-- `MavFrame.embed` is laxly monoidal with respect to `seq`. -/
theorem embed_seq_le (x y : α) :
    F.embed (F.seq.mul x y) ≤ F.toMavAlgebra.seq.mul (F.embed x) (F.embed y) := by
  rw [ChuPoset.le_def]
  have hpos :
      ClosedLowerSet.eta F.add_le_add (F.seq.mul x y) ≤
        F.closedSeq.mul (ClosedLowerSet.eta F.add_le_add x) (ClosedLowerSet.eta F.add_le_add y) :=
    ClosedLowerSet.eta_duoidalDay_mul_le F.add_le_add F.seq F.add_seq_interchange x y
  refine ⟨hpos, ?_⟩
  simp only [toMavAlgebra_seq_neg, embed_neg]
  have hres :
      F.closedSeq.mul
        (F.closedDay.himp (ClosedLowerSet.eta F.add_le_add x) F.closedOne)
        (F.closedDay.himp (ClosedLowerSet.eta F.add_le_add y) F.closedOne) ≤
        F.closedDay.himp
          (F.closedSeq.mul (ClosedLowerSet.eta F.add_le_add x)
            (ClosedLowerSet.eta F.add_le_add y))
          (F.closedSeq.mul F.closedOne F.closedOne) :=
    F.isDuoidal_closedDay_closedSeq.himp_seq_le
      (ClosedLowerSet.eta F.add_le_add x) F.closedOne
      (ClosedLowerSet.eta F.add_le_add y) F.closedOne
  have hone : F.closedSeq.mul F.closedOne F.closedOne = F.closedOne := by
    rw [← F.closedSeq_one_eq_closedOne, F.closedSeq.one_mul]
  rw [hone] at hres
  exact hres.trans (F.closedDay.himp_anti_left hpos F.closedOne)

/-- `MavFrame.embed` maps `F.add x y` below `F.toMavAlgebra.plus (F.embed x) (F.embed y)`. -/
theorem embed_add_le (x y : α) :
    F.embed (F.add x y) ≤ F.toMavAlgebra.plus (F.embed x) (F.embed y) := by
  let _ := F.closedCompleteLattice.toLattice
  have hpos :
      ClosedLowerSet.eta F.add_le_add (F.add x y) ≤
        ClosedLowerSet.eta F.add_le_add x ⊔ ClosedLowerSet.eta F.add_le_add y :=
    ClosedLowerSet.eta_op_le_sup F.add_le_add x y
  rw [ChuPoset.le_def]
  refine ⟨hpos, ?_⟩
  simp only [toMavAlgebra_plus_neg, embed_neg]
  rw [← F.closedDay.sup_himp]
  exact F.closedDay.himp_anti_left hpos F.closedOne

end FrameToAlgebra

end MavFrame

/-- Soundness of MAV for MAV-frame semantics: if `P ⟶* unit`, then in every MAV-frame `F`
and under every valuation into `ChuPoset F.closedDay F.closedOne`, `one ≤ interp F.toMavAlgebra V
P`. -/
theorem mavFrame_soundness {α : Type*} {P : MavStructure α} (h : Derives P .unit)
    {β : Type*} [PartialOrder β] (F : MavFrame β)
    (V : α → ChuPoset F.closedDay F.closedOne) :
    F.toMavAlgebra.one ≤ interp F.toMavAlgebra V P :=
  soundness F.toMavAlgebra V h

/-! ## Concrete Finite Benchmark Instances -/

/-- A concrete finite 4-element MAV-algebra on `ChuPoset.ChuBoolMix` with `seq` lifted from
`Pomonoid.ofInf Bool`. -/
def chuBoolMixMavAlgebra : MavAlgebra ChuPoset.ChuBoolMix :=
  let R := ResiduatedCommPomonoid.ofHeytingAlgebra Bool
  MavAlgebra.mkOfDuoidal
    (ChuPoset.starAutonomousPoset R true)
    (ChuPoset.isMix_self R)
    (ChuPoset.liftPomonoidSelf R (Pomonoid.ofInf Bool)
      (IsDuoidal.seq_duoidal_meet R.toPomonoid) rfl)
    (ChuPoset.liftPomonoidSelf_selfDual R (Pomonoid.ofInf Bool)
      (IsDuoidal.seq_duoidal_meet R.toPomonoid) rfl)
    (ChuPoset.isDuoidal_liftPomonoidSelf R (Pomonoid.ofInf Bool)
      (IsDuoidal.seq_duoidal_meet R.toPomonoid) rfl)

/-- On `chuBoolMixMavAlgebra`, tensor (`mul`), sequential composition (`seq.mul`), and binary
meet (`⊓`) are pairwise distinct. -/
theorem chuBoolMixMavAlgebra_ops_distinct :
    (∃ a : ChuPoset.ChuBoolMix,
        chuBoolMixMavAlgebra.mul a a ≠ chuBoolMixMavAlgebra.seq.mul a a) ∧
      (∃ a b : ChuPoset.ChuBoolMix, chuBoolMixMavAlgebra.seq.mul a b ≠ a ⊓ b) := by
  refine ⟨⟨⟨false, false, by decide⟩, fun h ↦ ?_⟩,
    ⟨⟨false, true, by decide⟩, ⟨true, false, by decide⟩, fun h ↦ ?_⟩⟩
  · have hneg := congrArg ChuPoset.neg h
    revert hneg
    decide
  · have hneg := congrArg ChuPoset.neg h
    revert hneg
    decide

/-- A concrete finite 2-element MAV-frame on `Bool` with `parr = (&&, true)`, `seq = (&&, true)`,
and `add = (||)`. -/
def boolMavFrame : MavFrame Bool where
  parr := CommPomonoid.ofInf Bool
  seq := Pomonoid.ofInf Bool
  add := (· || ·)
  add_le_add' {_ _ _ _} hab hcd := sup_le_sup hab hcd
  seq_one_eq' := rfl
  parr_duoidal_seq_interchange' := by decide
  add_parr_distrib' := by decide
  add_seq_interchange' := by decide
  add_one_le' := by decide

/-- The MAV-algebra induced from `boolMavFrame` is nontrivial. -/
theorem boolMavFrame_toMavAlgebra_nontrivial :
    ∃ a b : boolMavFrame.ModelCarrier, a ≠ b := by
  refine ⟨boolMavFrame.embed false, boolMavFrame.embed true, fun h ↦ ?_⟩
  have hpos := congrArg ChuPoset.pos h
  have hmem : true ∈ (boolMavFrame.embed true).pos :=
    ClosedLowerSet.self_mem_eta boolMavFrame.add_le_add true
  rw [← hpos, boolMavFrame.embed_pos,
    ClosedLowerSet.mem_eta_iff_of_op_self_le boolMavFrame.add_le_add (by decide : (false || false)
      ≤ false)] at hmem
  exact absurd hmem (by decide)

end

end Papers.arxiv_2404_06233
