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

/-!
# The Poset Chu Construction, $*$-Autonomous Lattices, and Duoidal Lifting

This module develops the order-theoretic Chu construction $\mathrm{Chu}(A, k)$ on a residuated
commutative pomonoid `R` over a partial order `α` with a chosen dualizing element `k : α`,
together with its $*$-autonomous, lattice, bounded, complete-lattice, and self-dual duoidal
lifting theory.

## Main definitions

- `PaperLib.ChuPoset`, `PaperLib.ChuPoset.instPartialOrder`, `PaperLib.ChuPoset.eta`:
  pairs `(pos, neg) : α × α` satisfying `R.mul pos neg ≤ k`, ordered by
  `a ≤ b ↔ a.pos ≤ b.pos ∧ b.neg ≤ a.neg`, with the order embedding `x ↦ ⟨x, R.himp x k, ...⟩`.
- `PaperLib.ChuPoset.one`, `PaperLib.ChuPoset.perp`, `PaperLib.ChuPoset.tensor`,
  `PaperLib.ChuPoset.starAutonomousPoset`: canonical $*$-autonomous partial order structure on
  `PaperLib.ChuPoset R k` when `[SemilatticeInf α]`.
- `PaperLib.ChuPoset.instLattice`, `PaperLib.ChuPoset.instBoundedOrder`,
  `PaperLib.ChuPoset.instCompleteLattice`: lattice, bounded-order, and complete-lattice structures
  inherited from `α`.
- `PaperLib.ChuPoset.liftPomonoid`, `PaperLib.ChuPoset.liftPomonoidSelf`: coordinatewise lifting
  of a duoidal pomonoid `seq` to a self-dual pomonoid on `PaperLib.ChuPoset R k`.
- Concrete models: `PaperLib.ChuPoset.ChuBoolMix`, `PaperLib.ChuPoset.ChuBoolNonMix`,
  `PaperLib.ChuPoset.ChuNonposInt`.

## Main results

- `PaperLib.IsDuoidal.himp_seq_le`: duoidal residual interchange inequality
  `seq.mul (R.himp w x) (R.himp y z) ≤ R.himp (seq.mul w y) (seq.mul x z)`.
- `PaperLib.ChuPoset.isMix_iff`, `PaperLib.ChuPoset.isMix_self`, `PaperLib.ChuPoset.eta_mul`,
  `PaperLib.ChuPoset.eta_one`: mix characterization (`k = R.one`) and strict monoidality of `eta`.
- `PaperLib.ChuPoset.joinOfMeet_eq_sup`: agreement of the De Morgan join with `⊔`.
- `PaperLib.ChuPoset.liftPomonoid_selfDual`, `PaperLib.ChuPoset.isDuoidal_liftPomonoid`,
  `PaperLib.ChuPoset.liftPomonoid_duoidal_parr_bot`, `PaperLib.ChuPoset.liftPomonoid_duoidal_parr`,
  `PaperLib.ChuPoset.isDuoidal_liftPomonoidSelf`,
  `PaperLib.ChuPoset.liftPomonoidSelf_duoidal_parr`: self-dual duoidal lifting theorems.
- `PaperLib.ChuPoset.chuBoolMix_isMix`, `PaperLib.ChuPoset.chuBoolNonMix_not_isMix`,
  `PaperLib.ChuPoset.chuNonposInt_infinite`, `PaperLib.ChuPoset.chuInt_unbounded`,
  `PaperLib.ChuPoset.liftPomonoid_sharp_hk`, `PaperLib.ChuPoset.liftPomonoid_sharp_hjk`:
  benchmark model properties and sharpness of the lifting hypotheses.

## References

* M. Barr, *$*$-Autonomous Categories*, Lecture Notes in Mathematics, vol. 752, Springer, 1979.
* M. Barr, *Linear logic, $*$-autonomous categories and cofree coalgebras*, Contemporary
  Mathematics, vol. 92, 1989.
-/

public section

namespace PaperLib

/-! ### Duoidal Residual Inequality -/

namespace IsDuoidal

/-- If `R` is a residuated commutative pomonoid duoidal over a pomonoid `seq`, then
`seq.mul (R.himp w x) (R.himp y z) ≤ R.himp (seq.mul w y) (seq.mul x z)`. -/
theorem himp_seq_le {α : Type*} [PartialOrder α] {R : ResiduatedCommPomonoid α}
    {seq : Pomonoid α} (h : IsDuoidal R.toPomonoid seq) (w x y z : α) :
    seq.mul (R.himp w x) (R.himp y z) ≤ R.himp (seq.mul w y) (seq.mul x z) := by
  rw [R.le_himp_iff]
  exact (h.interchange (R.himp w x) (R.himp y z) w y).trans
    (seq.mul_le_mul (R.himp_mul_le w x) (R.himp_mul_le y z))

end IsDuoidal

/-! ### Poset Chu Carrier, Order, and Embedding -/

/-- The poset Chu construction $\mathrm{Chu}(A, k)$ associated with a residuated commutative
pomonoid `R` on a partial order `α` and a dualizing element `k : α`, consisting of pairs
`(pos, neg) : α × α` satisfying `R.mul pos neg ≤ k`. -/
@[ext]
structure ChuPoset {α : Type*} [PartialOrder α]
    (R : ResiduatedCommPomonoid α) (k : α) where
  /-- Positive (primal) coordinate. -/
  pos : α
  /-- Negative (dual) coordinate. -/
  neg : α
  /-- Orthogonality pairing condition `R.mul pos neg ≤ k`. -/
  le_dual : R.mul pos neg ≤ k

namespace ChuPoset

section PartialOrderAndEta

variable {α : Type*} [PartialOrder α] {R : ResiduatedCommPomonoid α} {k : α}

/-- Decidable equality on `ChuPoset R k` induced from `α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (ChuPoset R k) :=
  fun a b ↦ decidable_of_iff (a.pos = b.pos ∧ a.neg = b.neg) ChuPoset.ext_iff.symm

/-- Partial order on `ChuPoset R k`: `a ≤ b ↔ a.pos ≤ b.pos ∧ b.neg ≤ a.neg`. -/
instance instPartialOrder : PartialOrder (ChuPoset R k) where
  le a b := a.pos ≤ b.pos ∧ b.neg ≤ a.neg
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ := ChuPoset.ext (h₁.1.antisymm h₂.1) (h₂.2.antisymm h₁.2)

/-- Order characterization on `ChuPoset R k`. -/
@[grind =] lemma le_def (a b : ChuPoset R k) : a ≤ b ↔ a.pos ≤ b.pos ∧ b.neg ≤ a.neg := Iff.rfl

/-- Constructor characterization of `≤` on `ChuPoset R k`. -/
@[simp, grind =] lemma mk_le_mk {p₁ n₁ p₂ n₂ : α}
    (h₁ : R.mul p₁ n₁ ≤ k) (h₂ : R.mul p₂ n₂ ≤ k) :
    (⟨p₁, n₁, h₁⟩ : ChuPoset R k) ≤ ⟨p₂, n₂, h₂⟩ ↔ p₁ ≤ p₂ ∧ n₂ ≤ n₁ := Iff.rfl

/-- Strict order characterization on `ChuPoset R k`. -/
@[grind =] lemma lt_def (a b : ChuPoset R k) :
    a < b ↔ (a.pos < b.pos ∧ b.neg ≤ a.neg) ∨ (a.pos ≤ b.pos ∧ b.neg < a.neg) := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  constructor
  · rintro ⟨⟨hp, hn⟩, hnot⟩
    by_cases hpn : b.pos ≤ a.pos
    · refine Or.inr ⟨hp, lt_of_le_not_ge hn ?_⟩
      exact fun han ↦ hnot ⟨hpn, han⟩
    · exact Or.inl ⟨lt_of_le_not_ge hp hpn, hn⟩
  · rintro (⟨hp, hn⟩ | ⟨hp, hn⟩)
    · exact ⟨⟨hp.le, hn⟩, fun h ↦ hp.not_ge h.1⟩
    · exact ⟨⟨hp, hn.le⟩, fun h ↦ hn.not_ge h.2⟩

/-- Constructor characterization of `<` on `ChuPoset R k`. -/
@[simp, grind =] lemma mk_lt_mk {p₁ n₁ p₂ n₂ : α}
    (h₁ : R.mul p₁ n₁ ≤ k) (h₂ : R.mul p₂ n₂ ≤ k) :
    (⟨p₁, n₁, h₁⟩ : ChuPoset R k) < ⟨p₂, n₂, h₂⟩ ↔
      (p₁ < p₂ ∧ n₂ ≤ n₁) ∨ (p₁ ≤ p₂ ∧ n₂ < n₁) :=
  lt_def ⟨p₁, n₁, h₁⟩ ⟨p₂, n₂, h₂⟩

/-- The Chu embedding `η^c : α ↪o ChuPoset R k` sending `x ↦ ⟨x, R.himp x k, R.mul_himp_le x k⟩`. -/
@[expose]
def eta (R : ResiduatedCommPomonoid α) (k : α) : α ↪o ChuPoset R k where
  toFun x := ⟨x, R.himp x k, R.mul_himp_le x k⟩
  inj' _ _ h := congrArg ChuPoset.pos h
  map_rel_iff' {_ _} := ⟨fun h ↦ h.1, fun h ↦ ⟨h, R.himp_anti_left h k⟩⟩

/-- Positive coordinate of `ChuPoset.eta`. -/
@[simp, grind =] lemma eta_pos (R : ResiduatedCommPomonoid α) (k x : α) :
    (eta R k x).pos = x := rfl

/-- Negative coordinate of `ChuPoset.eta`. -/
@[simp, grind =] lemma eta_neg (R : ResiduatedCommPomonoid α) (k x : α) :
    (eta R k x).neg = R.himp x k := rfl

/-- Explicit constructor form of `ChuPoset.eta`. -/
@[grind =] lemma eta_apply (R : ResiduatedCommPomonoid α) (k x : α) :
    eta R k x = ⟨x, R.himp x k, R.mul_himp_le x k⟩ := rfl

/-- Multiplicative unit `I = (R.one, k)` in `ChuPoset R k`. -/
@[expose]
def one (R : ResiduatedCommPomonoid α) (k : α) : ChuPoset R k where
  pos := R.one
  neg := k
  le_dual := (R.one_mul k).le

/-- Positive coordinate of `ChuPoset.one`. -/
@[simp, grind =] lemma one_pos (R : ResiduatedCommPomonoid α) (k : α) :
    (ChuPoset.one R k).pos = R.one := rfl

/-- Negative coordinate of `ChuPoset.one`. -/
@[simp, grind =] lemma one_neg (R : ResiduatedCommPomonoid α) (k : α) :
    (ChuPoset.one R k).neg = k := rfl

/-- Linear negation `¬(a^+, a^-) = (a^-, a^+)` on `ChuPoset R k`. -/
@[expose]
def perp (a : ChuPoset R k) : ChuPoset R k where
  pos := a.neg
  neg := a.pos
  le_dual := by rw [R.mul_comm]; exact a.le_dual

/-- Positive coordinate of `ChuPoset.perp`. -/
@[simp, grind =] lemma perp_pos (a : ChuPoset R k) : a.perp.pos = a.neg := rfl

/-- Negative coordinate of `ChuPoset.perp`. -/
@[simp, grind =] lemma perp_neg (a : ChuPoset R k) : a.perp.neg = a.pos := rfl

/-- Double negation identity on `ChuPoset R k`. -/
@[simp, grind =] lemma perp_perp (a : ChuPoset R k) : a.perp.perp = a := rfl

/-- Antitonicity of `ChuPoset.perp`. -/
lemma perp_anti {a b : ChuPoset R k} (h : a ≤ b) : b.perp ≤ a.perp := ⟨h.2, h.1⟩

/-- Order-reversing characterization of `ChuPoset.perp`. -/
@[simp, grind =] lemma perp_le_perp_iff {a b : ChuPoset R k} : a.perp ≤ b.perp ↔ b ≤ a :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, perp_anti⟩

end PartialOrderAndEta

/-! ### $*$-Autonomous Structure, Mix, and Strict Monoidality -/

section StarAutonomous

variable {α : Type*} [SemilatticeInf α] {R : ResiduatedCommPomonoid α} {k : α}

/-- Multiplicative conjunction (tensor) on `ChuPoset R k`:
`(a.pos * b.pos, (b.pos ⊸ a.neg) ⊓ (a.pos ⊸ b.neg))`. -/
@[expose]
def tensor (a b : ChuPoset R k) : ChuPoset R k where
  pos := R.mul a.pos b.pos
  neg := R.himp b.pos a.neg ⊓ R.himp a.pos b.neg
  le_dual := by
    calc
      R.mul (R.mul a.pos b.pos) (R.himp b.pos a.neg ⊓ R.himp a.pos b.neg)
          ≤ R.mul (R.mul a.pos b.pos) (R.himp b.pos a.neg) := R.mul_le_mul_right _ inf_le_left
      _ = R.mul a.pos (R.mul b.pos (R.himp b.pos a.neg)) := R.mul_assoc _ _ _
      _ ≤ R.mul a.pos a.neg := R.mul_le_mul_right a.pos (R.mul_himp_le b.pos a.neg)
      _ ≤ k := a.le_dual

/-- Positive coordinate of `ChuPoset.tensor`. -/
@[simp, grind =] lemma tensor_pos (a b : ChuPoset R k) :
    (tensor a b).pos = R.mul a.pos b.pos := rfl

/-- Negative coordinate of `ChuPoset.tensor`. -/
@[simp, grind =] lemma tensor_neg (a b : ChuPoset R k) :
    (tensor a b).neg = R.himp b.pos a.neg ⊓ R.himp a.pos b.neg := rfl

/-- The canonical $*$-autonomous partial order structure on `ChuPoset R k`. -/
@[expose]
def starAutonomousPoset (R : ResiduatedCommPomonoid α) (k : α) :
    StarAutonomousPoset (ChuPoset R k) where
  mul := tensor
  one := ChuPoset.one R k
  mul_assoc' a b c := by
    ext
    · simp [R.mul_assoc]
    · simp only [tensor_pos, tensor_neg, R.himp_inf, R.himp_himp, inf_assoc]
      rw [R.mul_comm c.pos b.pos, R.mul_comm c.pos a.pos]
  one_mul' a := by
    have hle : a.neg ≤ R.himp a.pos k := by
      rw [R.le_himp_iff, R.mul_comm]
      exact a.le_dual
    ext
    · simp
    · simp [inf_eq_right.mpr hle]
  mul_one' a := by
    have hle : a.neg ≤ R.himp a.pos k := by
      rw [R.le_himp_iff, R.mul_comm]
      exact a.le_dual
    ext
    · simp
    · simp [inf_eq_left.mpr hle]
  mul_le_mul' {_ _ _ _} hab hcd :=
    ⟨R.mul_le_mul hab.1 hcd.1, inf_le_inf (R.himp_mono hcd.1 hab.2) (R.himp_mono hab.1 hcd.2)⟩
  mul_comm' a b := by
    ext
    · simp [R.mul_comm]
    · simp [inf_comm]
  neg := ChuPoset.perp
  neg_anti' {_ _} hab := perp_anti hab
  neg_neg' := perp_perp
  mul_le_neg_iff' a b c := by
    rw [le_def, le_def]
    simp only [tensor_pos, tensor_neg, perp_pos, perp_neg, le_inf_iff, R.le_himp_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rwa [R.mul_comm a.pos c.pos]
      · exact h1
      · rwa [R.mul_comm b.pos c.pos]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h2, ?_, ?_⟩
      · rwa [R.mul_comm c.pos b.pos]
      · rwa [R.mul_comm c.pos a.pos]

/-- Multiplication in `ChuPoset.starAutonomousPoset` is `ChuPoset.tensor`. -/
@[simp, grind =] lemma starAutonomousPoset_mul (a b : ChuPoset R k) :
    (starAutonomousPoset R k).mul a b = tensor a b := rfl

/-- Unit in `ChuPoset.starAutonomousPoset` is `ChuPoset.one R k`. -/
@[simp, grind =] lemma starAutonomousPoset_one (R : ResiduatedCommPomonoid α) (k : α) :
    (starAutonomousPoset R k).one = ChuPoset.one R k := rfl

/-- Negation in `ChuPoset.starAutonomousPoset` is `ChuPoset.perp`. -/
@[simp, grind =] lemma starAutonomousPoset_neg (a : ChuPoset R k) :
    (starAutonomousPoset R k).neg a = a.perp := rfl

/-- Positive coordinate of `parr` in `ChuPoset.starAutonomousPoset`. -/
@[grind =] lemma parr_pos (a b : ChuPoset R k) :
    ((starAutonomousPoset R k).parr a b).pos = R.himp b.neg a.pos ⊓ R.himp a.neg b.pos := by
  rw [StarAutonomousPoset.parr_def]
  simp

/-- Negative coordinate of `parr` in `ChuPoset.starAutonomousPoset`. -/
@[grind =] lemma parr_neg (a b : ChuPoset R k) :
    ((starAutonomousPoset R k).parr a b).neg = R.mul a.neg b.neg := by
  rw [StarAutonomousPoset.parr_def]
  simp

/-- Positive coordinate of the induced residual in `ChuPoset.starAutonomousPoset`. -/
@[grind =] lemma toResiduatedCommPomonoid_himp_pos (b c : ChuPoset R k) :
    ((starAutonomousPoset R k).toResiduatedCommPomonoid.himp b c).pos =
      R.himp c.neg b.neg ⊓ R.himp b.pos c.pos := by
  rw [StarAutonomousPoset.toResiduatedCommPomonoid_himp]
  simp

/-- Negative coordinate of the induced residual in `ChuPoset.starAutonomousPoset`. -/
@[grind =] lemma toResiduatedCommPomonoid_himp_neg (b c : ChuPoset R k) :
    ((starAutonomousPoset R k).toResiduatedCommPomonoid.himp b c).neg = R.mul b.pos c.neg := by
  rw [StarAutonomousPoset.toResiduatedCommPomonoid_himp]
  simp

/-- `ChuPoset.starAutonomousPoset R k` satisfies `IsMix` if and only if `k = R.one`. -/
theorem isMix_iff (R : ResiduatedCommPomonoid α) (k : α) :
    (starAutonomousPoset R k).IsMix ↔ k = R.one := by
  rw [StarAutonomousPoset.isMix_iff]
  constructor
  · intro h
    simpa using congrArg ChuPoset.pos h
  · rintro rfl
    ext <;> simp

/-- `ChuPoset.starAutonomousPoset R R.one` always satisfies the mix condition. -/
theorem isMix_self (R : ResiduatedCommPomonoid α) :
    (starAutonomousPoset R R.one).IsMix :=
  (isMix_iff R R.one).mpr rfl

/-- The Chu embedding `ChuPoset.eta` strictly preserves multiplication. -/
theorem eta_mul (R : ResiduatedCommPomonoid α) (k : α) (x y : α) :
    eta R k (R.mul x y) = (starAutonomousPoset R k).mul (eta R k x) (eta R k y) := by
  ext
  · simp
  · simp [R.himp_himp, R.mul_comm y x]

/-- The Chu embedding `ChuPoset.eta` strictly preserves the monoidal unit. -/
theorem eta_one (R : ResiduatedCommPomonoid α) (k : α) :
    eta R k R.one = (starAutonomousPoset R k).one := by
  ext <;> simp

end StarAutonomous

/-! ### Lattice, BoundedOrder, and CompleteLattice Structures -/

section LatticeStructure

section Lattice

variable {α : Type*} [Lattice α] {R : ResiduatedCommPomonoid α} {k : α}

/-- Lattice structure on `ChuPoset R k` induced by `[Lattice α]`, with meets
`(a.pos ⊓ b.pos, a.neg ⊔ b.neg)` and joins `(a.pos ⊔ b.pos, a.neg ⊓ b.neg)`. -/
instance instLattice : Lattice (ChuPoset R k) where
  inf a b := ⟨a.pos ⊓ b.pos, a.neg ⊔ b.neg, by
    rw [R.mul_sup]
    exact sup_le
      ((R.mul_le_mul_left inf_le_left a.neg).trans a.le_dual)
      ((R.mul_le_mul_left inf_le_right b.neg).trans b.le_dual)⟩
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  sup a b := ⟨a.pos ⊔ b.pos, a.neg ⊓ b.neg, by
    rw [R.sup_mul]
    exact sup_le
      ((R.mul_le_mul_right a.pos inf_le_left).trans a.le_dual)
      ((R.mul_le_mul_right b.pos inf_le_right).trans b.le_dual)⟩
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩

/-- Positive coordinate of binary meet in `ChuPoset R k`. -/
@[simp, grind =] lemma inf_pos (a b : ChuPoset R k) : (a ⊓ b).pos = a.pos ⊓ b.pos := rfl

/-- Negative coordinate of binary meet in `ChuPoset R k`. -/
@[simp, grind =] lemma inf_neg (a b : ChuPoset R k) : (a ⊓ b).neg = a.neg ⊔ b.neg := rfl

/-- Positive coordinate of binary join in `ChuPoset R k`. -/
@[simp, grind =] lemma sup_pos (a b : ChuPoset R k) : (a ⊔ b).pos = a.pos ⊔ b.pos := rfl

/-- Negative coordinate of binary join in `ChuPoset R k`. -/
@[simp, grind =] lemma sup_neg (a b : ChuPoset R k) : (a ⊔ b).neg = a.neg ⊓ b.neg := rfl

/-- The De Morgan join `joinOfMeet` from `ChuPoset.starAutonomousPoset` agrees with `⊔`. -/
theorem joinOfMeet_eq_sup (R : ResiduatedCommPomonoid α) (k : α) (a b : ChuPoset R k) :
    (starAutonomousPoset R k).joinOfMeet a b = a ⊔ b :=
  StarAutonomousPoset.joinOfMeet_eq_sup (starAutonomousPoset R k) a b

end Lattice

section Bounded

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {R : ResiduatedCommPomonoid α} {k : α}

/-- Bounded order structure on `ChuPoset R k` with `⊤ = (⊤, ⊥)` and `⊥ = (⊥, ⊤)`. -/
instance instBoundedOrder : BoundedOrder (ChuPoset R k) where
  top := ⟨⊤, ⊥, by
    have h : R.mul (⊥ : α) ⊤ ≤ ⊥ := R.le_himp_iff.mp bot_le
    rw [R.mul_comm] at h
    exact h.trans bot_le⟩
  le_top _ := ⟨le_top, bot_le⟩
  bot := ⟨⊥, ⊤, (R.le_himp_iff.mp (bot_le : (⊥ : α) ≤ R.himp ⊤ ⊥)).trans bot_le⟩
  bot_le _ := ⟨bot_le, le_top⟩

/-- Positive coordinate of `⊤` in `ChuPoset R k`. -/
@[simp, grind =] lemma top_pos : (⊤ : ChuPoset R k).pos = ⊤ := rfl

/-- Negative coordinate of `⊤` in `ChuPoset R k`. -/
@[simp, grind =] lemma top_neg : (⊤ : ChuPoset R k).neg = ⊥ := rfl

/-- Positive coordinate of `⊥` in `ChuPoset R k`. -/
@[simp, grind =] lemma bot_pos : (⊥ : ChuPoset R k).pos = ⊥ := rfl

/-- Negative coordinate of `⊥` in `ChuPoset R k`. -/
@[simp, grind =] lemma bot_neg : (⊥ : ChuPoset R k).neg = ⊤ := rfl

end Bounded

section Complete

variable {α : Type*} [CompleteLattice α] {R : ResiduatedCommPomonoid α} {k : α}

/-- Complete lattice structure on `ChuPoset R k` induced by `[CompleteLattice α]`. -/
instance instCompleteLattice : CompleteLattice (ChuPoset R k) where
  __ := instLattice
  __ := instBoundedOrder
  sInf S := ⟨⨅ a ∈ S, a.pos, ⨆ a ∈ S, a.neg, by
    rw [← R.le_himp_iff_right]
    refine iSup₂_le fun a ha ↦ ?_
    rw [R.le_himp_iff_right]
    exact (R.mul_le_mul_left (iInf₂_le a ha) a.neg).trans a.le_dual⟩
  sSup S := ⟨⨆ a ∈ S, a.pos, ⨅ a ∈ S, a.neg, by
    rw [← R.le_himp_iff]
    refine iSup₂_le fun a ha ↦ ?_
    rw [R.le_himp_iff]
    exact (R.mul_le_mul_right a.pos (iInf₂_le a ha)).trans a.le_dual⟩
  isGLB_sInf S :=
    ⟨fun a ha ↦ ⟨biInf_le (fun x ↦ x.pos) ha, le_biSup (fun x ↦ x.neg) ha⟩,
     fun _ hb ↦ ⟨le_iInf₂ fun a ha ↦ (hb ha).1, iSup₂_le fun a ha ↦ (hb ha).2⟩⟩
  isLUB_sSup S :=
    ⟨fun a ha ↦ ⟨le_biSup (fun x ↦ x.pos) ha, biInf_le (fun x ↦ x.neg) ha⟩,
     fun _ hb ↦ ⟨iSup₂_le fun a ha ↦ (hb ha).1, le_iInf₂ fun a ha ↦ (hb ha).2⟩⟩

/-- Positive coordinate of `sInf` in `ChuPoset R k`. -/
@[simp, grind =] lemma sInf_pos (S : Set (ChuPoset R k)) :
    (sInf S).pos = ⨅ a ∈ S, a.pos := rfl

/-- Negative coordinate of `sInf` in `ChuPoset R k`. -/
@[simp, grind =] lemma sInf_neg (S : Set (ChuPoset R k)) :
    (sInf S).neg = ⨆ a ∈ S, a.neg := rfl

/-- Positive coordinate of `sSup` in `ChuPoset R k`. -/
@[simp, grind =] lemma sSup_pos (S : Set (ChuPoset R k)) :
    (sSup S).pos = ⨆ a ∈ S, a.pos := rfl

/-- Negative coordinate of `sSup` in `ChuPoset R k`. -/
@[simp, grind =] lemma sSup_neg (S : Set (ChuPoset R k)) :
    (sSup S).neg = ⨅ a ∈ S, a.neg := rfl

/-- Positive coordinate of `iInf` in `ChuPoset R k`. -/
@[grind =] lemma iInf_pos {ι : Sort*} (f : ι → ChuPoset R k) :
    (⨅ i, f i).pos = ⨅ i, (f i).pos := by
  refine le_antisymm (le_iInf fun i ↦ (le_def _ _).mp (iInf_le f i) |>.1) ?_
  conv_rhs => rw [iInf, sInf_pos]
  exact le_iInf₂ fun a ⟨i, hi⟩ ↦ hi ▸ iInf_le (fun j ↦ (f j).pos) i

/-- Negative coordinate of `iInf` in `ChuPoset R k`. -/
@[grind =] lemma iInf_neg {ι : Sort*} (f : ι → ChuPoset R k) :
    (⨅ i, f i).neg = ⨆ i, (f i).neg := by
  refine le_antisymm ?_ (iSup_le fun i ↦ (le_def _ _).mp (iInf_le f i) |>.2)
  rw [iInf, sInf_neg]
  exact iSup₂_le fun a ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ (f j).neg) i

/-- Positive coordinate of `iSup` in `ChuPoset R k`. -/
@[grind =] lemma iSup_pos {ι : Sort*} (f : ι → ChuPoset R k) :
    (⨆ i, f i).pos = ⨆ i, (f i).pos := by
  refine le_antisymm ?_ (iSup_le fun i ↦ (le_def _ _).mp (le_iSup f i) |>.1)
  rw [iSup, sSup_pos]
  exact iSup₂_le fun a ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ (f j).pos) i

/-- Negative coordinate of `iSup` in `ChuPoset R k`. -/
@[grind =] lemma iSup_neg {ι : Sort*} (f : ι → ChuPoset R k) :
    (⨆ i, f i).neg = ⨅ i, (f i).neg := by
  refine le_antisymm (le_iInf fun i ↦ (le_def _ _).mp (le_iSup f i) |>.2) ?_
  rw [iSup, sSup_neg]
  exact le_iInf₂ fun a ⟨i, hi⟩ ↦ hi ▸ iInf_le (fun j ↦ (f j).neg) i

end Complete

end LatticeStructure

/-! ### Self-Dual Pomonoid Lifting and Duoidality -/

section DuoidalLifting

variable {α : Type*} [PartialOrder α]

/-- Coordinatewise lifting of a pomonoid `seq` duoidal under `R` to `ChuPoset R k` whenever
`seq.mul k k ≤ k` and `seq.one ≤ k`. -/
@[expose]
def liftPomonoid (R : ResiduatedCommPomonoid α) (k : α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k) (hjk : seq.one ≤ k) :
    Pomonoid (ChuPoset R k) where
  mul x y := ⟨seq.mul x.pos y.pos, seq.mul x.neg y.neg,
    (hduoidal.interchange x.pos y.pos x.neg y.neg).trans
      ((seq.mul_le_mul x.le_dual y.le_dual).trans hk)⟩
  one := ⟨seq.one, seq.one, hduoidal.one₂_mul_le.trans hjk⟩
  mul_assoc' x y z := by ext <;> simp [seq.mul_assoc]
  one_mul' x := by ext <;> simp
  mul_one' x := by ext <;> simp
  mul_le_mul' {_ _ _ _} hab hcd := ⟨seq.mul_le_mul hab.1 hcd.1, seq.mul_le_mul hab.2 hcd.2⟩

/-- Positive coordinate of multiplication in `ChuPoset.liftPomonoid`. -/
@[simp, grind =] lemma liftPomonoid_mul_pos (R : ResiduatedCommPomonoid α) (k : α)
    (seq : Pomonoid α) (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k)
    (hjk : seq.one ≤ k) (x y : ChuPoset R k) :
    ((liftPomonoid R k seq hduoidal hk hjk).mul x y).pos = seq.mul x.pos y.pos := rfl

/-- Negative coordinate of multiplication in `ChuPoset.liftPomonoid`. -/
@[simp, grind =] lemma liftPomonoid_mul_neg (R : ResiduatedCommPomonoid α) (k : α)
    (seq : Pomonoid α) (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k)
    (hjk : seq.one ≤ k) (x y : ChuPoset R k) :
    ((liftPomonoid R k seq hduoidal hk hjk).mul x y).neg = seq.mul x.neg y.neg := rfl

/-- Positive coordinate of unit in `ChuPoset.liftPomonoid`. -/
@[simp, grind =] lemma liftPomonoid_one_pos (R : ResiduatedCommPomonoid α) (k : α)
    (seq : Pomonoid α) (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k)
    (hjk : seq.one ≤ k) : (liftPomonoid R k seq hduoidal hk hjk).one.pos = seq.one := rfl

/-- Negative coordinate of unit in `ChuPoset.liftPomonoid`. -/
@[simp, grind =] lemma liftPomonoid_one_neg (R : ResiduatedCommPomonoid α) (k : α)
    (seq : Pomonoid α) (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k)
    (hjk : seq.one ≤ k) : (liftPomonoid R k seq hduoidal hk hjk).one.neg = seq.one := rfl

/-- Self-duality of `ChuPoset.liftPomonoid` with respect to `ChuPoset.perp`. -/
theorem liftPomonoid_perp_mul (R : ResiduatedCommPomonoid α) (k : α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k) (hjk : seq.one ≤ k)
    (x y : ChuPoset R k) :
    ((liftPomonoid R k seq hduoidal hk hjk).mul x y).perp =
      (liftPomonoid R k seq hduoidal hk hjk).mul x.perp y.perp := by
  ext <;> simp

/-- Invariance of the unit of `ChuPoset.liftPomonoid` under `ChuPoset.perp`. -/
theorem liftPomonoid_perp_one (R : ResiduatedCommPomonoid α) (k : α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k) (hjk : seq.one ≤ k) :
    (liftPomonoid R k seq hduoidal hk hjk).one.perp =
      (liftPomonoid R k seq hduoidal hk hjk).one := by
  ext <;> simp

/-- Specialized lifted self-dual pomonoid on `ChuPoset R R.one` when `seq.one = R.one`,
making the unit compatibility conditions automatic. -/
@[expose]
def liftPomonoidSelf (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) :
    Pomonoid (ChuPoset R R.one) :=
  liftPomonoid R R.one seq hduoidal (by rw [← hone, seq.one_mul]) hone.le

/-- Multiplication in `ChuPoset.liftPomonoidSelf` coincides with `liftPomonoid`. -/
@[grind =] lemma liftPomonoidSelf_mul (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) (x y : ChuPoset R R.one) :
    (liftPomonoidSelf R seq hduoidal hone).mul x y =
      (liftPomonoid R R.one seq hduoidal (by rw [← hone, seq.one_mul]) hone.le).mul x y := rfl

/-- Positive coordinate of multiplication in `ChuPoset.liftPomonoidSelf`. -/
@[simp, grind =] lemma liftPomonoidSelf_mul_pos (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) (x y : ChuPoset R R.one) :
    ((liftPomonoidSelf R seq hduoidal hone).mul x y).pos = seq.mul x.pos y.pos := rfl

/-- Negative coordinate of multiplication in `ChuPoset.liftPomonoidSelf`. -/
@[simp, grind =] lemma liftPomonoidSelf_mul_neg (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) (x y : ChuPoset R R.one) :
    ((liftPomonoidSelf R seq hduoidal hone).mul x y).neg = seq.mul x.neg y.neg := rfl

/-- When `seq.one = R.one`, the lifted unit in `ChuPoset.liftPomonoidSelf` coincides with
`ChuPoset.one R R.one`. -/
@[simp, grind =] lemma liftPomonoidSelf_one (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) :
    (liftPomonoidSelf R seq hduoidal hone).one = ChuPoset.one R R.one := by
  ext <;> simp [liftPomonoidSelf, hone]

end DuoidalLifting

section SemilatticeInfDuoidal

variable {α : Type*} [SemilatticeInf α]

/-- Self-duality of `ChuPoset.liftPomonoid` with respect to `(starAutonomousPoset R k).neg`. -/
theorem liftPomonoid_selfDual (R : ResiduatedCommPomonoid α) (k : α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k) (hjk : seq.one ≤ k)
    (x y : ChuPoset R k) :
    (starAutonomousPoset R k).neg ((liftPomonoid R k seq hduoidal hk hjk).mul x y) =
      (liftPomonoid R k seq hduoidal hk hjk).mul
        ((starAutonomousPoset R k).neg x) ((starAutonomousPoset R k).neg y) :=
  liftPomonoid_perp_mul R k seq hduoidal hk hjk x y

/-- Invariance of the lifted unit under `(starAutonomousPoset R k).neg`. -/
theorem liftPomonoid_star_neg_one (R : ResiduatedCommPomonoid α) (k : α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k) (hjk : seq.one ≤ k) :
    (starAutonomousPoset R k).neg (liftPomonoid R k seq hduoidal hk hjk).one =
      (liftPomonoid R k seq hduoidal hk hjk).one :=
  liftPomonoid_perp_one R k seq hduoidal hk hjk

/-- Lifting theorem: `ChuPoset.starAutonomousPoset R k` is duoidal over
`ChuPoset.liftPomonoid R k seq hduoidal hk hjk`. -/
theorem isDuoidal_liftPomonoid (R : ResiduatedCommPomonoid α) (k : α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k) (hjk : seq.one ≤ k) :
    IsDuoidal (starAutonomousPoset R k).toPomonoid
      (liftPomonoid R k seq hduoidal hk hjk) where
  interchange w x y z := by
    rw [le_def]
    refine ⟨hduoidal.interchange w.pos x.pos y.pos z.pos, ?_⟩
    simp only [starAutonomousPoset_mul, tensor_neg, liftPomonoid_mul_pos, liftPomonoid_mul_neg]
    exact (IsDuoidal.mul_inf_interchange seq _ _ _ _).trans
      (inf_le_inf (hduoidal.himp_seq_le y.pos w.neg z.pos x.neg)
        (hduoidal.himp_seq_le w.pos y.neg x.pos z.neg))
  one₂_mul_le := by
    rw [le_def]
    refine ⟨hduoidal.one₂_mul_le, ?_⟩
    simp only [starAutonomousPoset_mul, tensor_neg, liftPomonoid_one_pos, liftPomonoid_one_neg]
    have h1 : seq.one ≤ R.himp seq.one seq.one := R.le_himp_iff.mpr hduoidal.one₂_mul_le
    exact le_inf h1 h1
  one₁_le_seq := by
    rw [le_def]
    refine ⟨hduoidal.one₁_le_seq, ?_⟩
    simpa using hk
  one₁_le_one₂ := by
    rw [le_def]
    refine ⟨hduoidal.one₁_le_one₂, ?_⟩
    simpa using hjk

/-- `ChuPoset.liftPomonoid` is duoidal over `parrBotCommPomonoid` of `starAutonomousPoset R k`. -/
theorem liftPomonoid_duoidal_parr_bot (R : ResiduatedCommPomonoid α) (k : α)
    (seq : Pomonoid α) (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul k k ≤ k)
    (hjk : seq.one ≤ k) :
    IsDuoidal (liftPomonoid R k seq hduoidal hk hjk)
      (starAutonomousPoset R k).parrBotCommPomonoid.toPomonoid :=
  (starAutonomousPoset R k).seq_duoidal_parr_bot _
    (isDuoidal_liftPomonoid R k seq hduoidal hk hjk)
    (liftPomonoid_selfDual R k seq hduoidal hk hjk)

/-- When `k = R.one`, `ChuPoset.liftPomonoid` is duoidal over `parrCommPomonoid`. -/
theorem liftPomonoid_duoidal_parr (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hk : seq.mul R.one R.one ≤ R.one)
    (hjk : seq.one ≤ R.one) :
    IsDuoidal (liftPomonoid R R.one seq hduoidal hk hjk)
      ((starAutonomousPoset R R.one).parrCommPomonoid (isMix_self R)).toPomonoid :=
  (starAutonomousPoset R R.one).seq_duoidal_parr (isMix_self R) _
    (isDuoidal_liftPomonoid R R.one seq hduoidal hk hjk)
    (liftPomonoid_selfDual R R.one seq hduoidal hk hjk)

/-- Self-duality of `ChuPoset.liftPomonoidSelf`. -/
theorem liftPomonoidSelf_selfDual (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) (x y : ChuPoset R R.one) :
    (starAutonomousPoset R R.one).neg ((liftPomonoidSelf R seq hduoidal hone).mul x y) =
      (liftPomonoidSelf R seq hduoidal hone).mul
        ((starAutonomousPoset R R.one).neg x) ((starAutonomousPoset R R.one).neg y) := by
  ext <;> simp

/-- `ChuPoset.starAutonomousPoset R R.one` is duoidal over `ChuPoset.liftPomonoidSelf`. -/
theorem isDuoidal_liftPomonoidSelf (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) :
    IsDuoidal (starAutonomousPoset R R.one).toPomonoid
      (liftPomonoidSelf R seq hduoidal hone) :=
  isDuoidal_liftPomonoid R R.one seq hduoidal (by rw [← hone, seq.one_mul]) hone.le

/-- `ChuPoset.liftPomonoidSelf` is duoidal over the `parr` monoid on `ChuPoset R R.one`. -/
theorem liftPomonoidSelf_duoidal_parr (R : ResiduatedCommPomonoid α) (seq : Pomonoid α)
    (hduoidal : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one) :
    IsDuoidal (liftPomonoidSelf R seq hduoidal hone)
      ((starAutonomousPoset R R.one).parrCommPomonoid (isMix_self R)).toPomonoid :=
  liftPomonoid_duoidal_parr R seq hduoidal (by rw [← hone, seq.one_mul]) hone.le

end SemilatticeInfDuoidal

/-! ### Concrete Models and Sharpness Examples -/

section Examples

/-- The 4-element mix $*$-autonomous complete lattice `ChuPoset (ofHeytingAlgebra Bool) true`. -/
abbrev ChuBoolMix : Type := ChuPoset (ResiduatedCommPomonoid.ofHeytingAlgebra Bool) true

/-- `ChuBoolMix` satisfies `IsMix`. -/
theorem chuBoolMix_isMix :
    (starAutonomousPoset (ResiduatedCommPomonoid.ofHeytingAlgebra Bool) true).IsMix :=
  isMix_self _

/-- `ChuBoolMix` is nontrivial and non-idempotent under `⊗`, witnessed by `(false, false)`. -/
theorem chuBoolMix_nontrivial_non_idem :
    ∃ a : ChuBoolMix, (starAutonomousPoset _ true).mul a a ≠ a := by
  refine ⟨⟨false, false, by simp⟩, ?_⟩
  intro h
  have hneg := congrArg ChuPoset.neg h
  simp at hneg

/-- The 3-element non-mix $*$-autonomous complete lattice
`ChuPoset (ofHeytingAlgebra Bool) false`, showing `k = R.one` is sharp in `isMix_iff`. -/
abbrev ChuBoolNonMix : Type := ChuPoset (ResiduatedCommPomonoid.ofHeytingAlgebra Bool) false

/-- `ChuBoolNonMix` fails `IsMix` since `false ≠ true`. -/
theorem chuBoolNonMix_not_isMix :
    ¬ (starAutonomousPoset (ResiduatedCommPomonoid.ofHeytingAlgebra Bool) false).IsMix := by
  rw [isMix_iff]
  simp

/-- `ChuBoolNonMix` is nontrivial, witnessed by `⊥ ≠ ⊤`. -/
theorem chuBoolNonMix_nontrivial : Nontrivial ChuBoolNonMix := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hp := congrArg ChuPoset.pos h
  simp at hp

/-- Infinite non-Boolean mix $*$-autonomous lattice on `ResiduatedCommPomonoid.nonposIntRL`,
carrying a lifted self-dual duoidal pomonoid distinct from `tensor` and `⊓`. -/
abbrev ChuNonposInt : Type :=
  ChuPoset ResiduatedCommPomonoid.nonposIntRL ResiduatedCommPomonoid.nonposIntRL.one

/-- `ChuNonposInt` satisfies `IsMix`. -/
theorem chuNonposInt_isMix :
    (starAutonomousPoset ResiduatedCommPomonoid.nonposIntRL
      ResiduatedCommPomonoid.nonposIntRL.one).IsMix :=
  isMix_self _

/-- `ChuNonposInt` is infinite, via the injective Chu embedding of `ℕ` via `-n`. -/
theorem chuNonposInt_infinite :
    Function.Injective (fun n : ℕ ↦
      eta ResiduatedCommPomonoid.nonposIntRL ResiduatedCommPomonoid.nonposIntRL.one
        ⟨-(n : ℤ), by omega⟩) := by
  intro m n h
  have hpos := congrArg (fun a ↦ (ChuPoset.pos a).1) h
  change -(m : ℤ) = -(n : ℤ) at hpos
  omega

/-- The lifted self-dual pomonoid `liftPomonoidSelf` from `nonposIntRL.toPomonoid` on
`ChuNonposInt` is duoidal under `starAutonomousPoset` and strictly distinct from `tensor`
and `⊓`. -/
private theorem chuNonposInt_lift_witness :
    let R := ResiduatedCommPomonoid.nonposIntRL
    let S := starAutonomousPoset R R.one
    let L := liftPomonoidSelf R R.toPomonoid (IsDuoidal.self_of_comm R.toCommPomonoid) rfl
    IsDuoidal S.toPomonoid L ∧
      (∀ x y : ChuPoset R R.one, S.neg (L.mul x y) = L.mul (S.neg x) (S.neg y)) ∧
      (∃ a : ChuPoset R R.one, L.mul a a ≠ S.mul a a ∧ L.mul a a ≠ a ⊓ a) := by
  intro R S L
  refine ⟨isDuoidal_liftPomonoidSelf R R.toPomonoid (IsDuoidal.self_of_comm R.toCommPomonoid) rfl,
    fun x y ↦ liftPomonoid_selfDual R R.one R.toPomonoid _ _ _ x y, ?_⟩
  let negOne : ResiduatedLattice.NonposIntRL := ⟨-1, by omega⟩
  have hle : R.mul R.one negOne ≤ R.one := by
    rw [R.one_mul]
    exact ResiduatedLattice.NonposIntRL.isIntegral negOne
  let a : ChuPoset R R.one := ⟨R.one, negOne, hle⟩
  refine ⟨a, ?_, ?_⟩
  · intro h
    have hneg := congrArg (fun c ↦ (ChuPoset.neg c).1) h
    have hlhs : (L.mul a a).neg.1 = -2 := by
      change (negOne * negOne : ResiduatedLattice.NonposIntRL).1 = -2
      rw [ResiduatedLattice.NonposIntRL.val_mul]
      simp [negOne]
    have hrhs : (S.mul a a).neg.1 = -1 := by
      change (R.himp R.one negOne ⊓ R.himp R.one negOne).1 = -1
      rw [R.himp_one_left, inf_idem]
    omega
  · intro h
    have hneg := congrArg (fun c ↦ (ChuPoset.neg c).1) h
    have hlhs : (L.mul a a).neg.1 = -2 := by
      change (negOne * negOne : ResiduatedLattice.NonposIntRL).1 = -2
      rw [ResiduatedLattice.NonposIntRL.val_mul]
      simp [negOne]
    have hrhs : (a ⊓ a).neg.1 = -1 := by
      simp [a, negOne]
    omega

/-- `ChuNonposInt` also lifts the meet pomonoid `(⊓, 0)` on `NonposIntRL` as a self-dual
duoidal pomonoid under `starAutonomousPoset`. -/
private theorem chuNonposInt_min_duoidal_witness :
    let R := ResiduatedCommPomonoid.nonposIntRL
    let S := starAutonomousPoset R R.one
    ∃ (seq : Pomonoid ResiduatedLattice.NonposIntRL)
      (hdu : IsDuoidal R.toPomonoid seq) (hone : seq.one = R.one),
      (∀ x y, seq.mul x y = x ⊓ y) ∧
        IsDuoidal S.toPomonoid (liftPomonoidSelf R seq hdu hone) := by
  intro R S
  let seq : Pomonoid ResiduatedLattice.NonposIntRL :=
    { mul := (· ⊓ ·)
      one := R.one
      mul_assoc' := inf_assoc
      one_mul' := fun x ↦ inf_eq_right.mpr (ResiduatedLattice.NonposIntRL.isIntegral x)
      mul_one' := fun x ↦ inf_eq_left.mpr (ResiduatedLattice.NonposIntRL.isIntegral x)
      mul_le_mul' := fun hab hcd ↦ inf_le_inf hab hcd }
  have hdu : IsDuoidal R.toPomonoid seq :=
    IsDuoidal.of_common_unit rfl (IsDuoidal.mul_inf_interchange R.toPomonoid)
  exact ⟨seq, hdu, rfl, fun _ _ ↦ rfl, isDuoidal_liftPomonoidSelf R seq hdu rfl⟩

/-- `ChuPoset ResiduatedCommPomonoid.intAdd 0` is an unbounded $*$-autonomous lattice with `IsMix`
(no greatest element exists). -/
theorem chuInt_unbounded :
    ¬ ∃ t : ChuPoset ResiduatedCommPomonoid.intAdd 0,
      ∀ a : ChuPoset ResiduatedCommPomonoid.intAdd 0, a ≤ t := by
  rintro ⟨t, ht⟩
  have hlt := (ht (eta ResiduatedCommPomonoid.intAdd 0 (t.pos + 1))).1
  change t.pos + 1 ≤ t.pos at hlt
  omega

/-- Sharpness witness for `hk : seq.mul k k ≤ k` in `liftPomonoid`: on `ℤ` with `k = 1`,
`seq.one ≤ k` and `IsDuoidal` hold, yet `seq.mul k k ≤ k` fails and `ChuPoset intAdd 1` is not
closed under coordinatewise `seq.mul`. -/
theorem liftPomonoid_sharp_hk :
    let R := ResiduatedCommPomonoid.intAdd
    let seq := R.toPomonoid
    IsDuoidal R.toPomonoid seq ∧ seq.one ≤ (1 : ℤ) ∧
      ∃ a : ChuPoset R (1 : ℤ), ¬ R.mul (seq.mul a.pos a.pos) (seq.mul a.neg a.neg) ≤ 1 := by
  refine ⟨IsDuoidal.self_of_comm _, ?_, ChuPoset.one _ 1, ?_⟩
  · change (0 : ℤ) ≤ 1; omega
  · change ¬ (0 + 0) + (1 + 1) ≤ (1 : ℤ); omega

/-- Sharpness witness for `hjk : seq.one ≤ k` in `liftPomonoid`: on `ℤ` with `k = -1`,
`seq.mul k k ≤ k` and `IsDuoidal` hold, yet `seq.one ≤ k` fails and `(seq.one, seq.one)` does
not lie in `ChuPoset intAdd (-1)`. -/
theorem liftPomonoid_sharp_hjk :
    let R := ResiduatedCommPomonoid.intAdd
    let seq := R.toPomonoid
    IsDuoidal R.toPomonoid seq ∧ seq.mul (-1 : ℤ) (-1) ≤ -1 ∧
      ¬ R.mul seq.one seq.one ≤ (-1 : ℤ) := by
  refine ⟨IsDuoidal.self_of_comm _, ?_, ?_⟩
  · change (-1 : ℤ) + (-1) ≤ -1; omega
  · change ¬ (0 : ℤ) + 0 ≤ -1; omega

end Examples

end ChuPoset

end PaperLib
