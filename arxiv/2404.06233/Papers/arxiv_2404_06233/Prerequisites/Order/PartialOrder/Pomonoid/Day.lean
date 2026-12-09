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
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.Principal

/-!
# Day Convolution Pomonoids, Residuals, and Duoidal Preservation on Lower Sets

This module develops Day convolution for partially ordered monoids (`PaperLib.Pomonoid`),
commutative pomonoids (`PaperLib.CommPomonoid`), residuated commutative pomonoids
(`PaperLib.ResiduatedCommPomonoid`), and duoidal pairs (`PaperLib.IsDuoidal`) on the complete
lattice `LowerSet α` of lower sets of a partial order `α`.

## Main definitions

- `PaperLib.LowerSet.iicOrderEmbedding`: principal lower-set order embedding `α ↪o LowerSet α`.
- `PaperLib.Pomonoid.dayMul`, `PaperLib.Pomonoid.dayOne`, `PaperLib.Pomonoid.day`: Day convolution
  product, unit, and pomonoid structure on `LowerSet α`.
- `PaperLib.Pomonoid.dayLdiv`, `PaperLib.Pomonoid.dayRdiv`: general non-commutative left and right
  Day residuals on `LowerSet α`.
- `PaperLib.CommPomonoid.dayHimp`, `PaperLib.CommPomonoid.day`,
  `PaperLib.CommPomonoid.dayResiduated`: commutative Day residual, commutative pomonoid, and
  residuated commutative pomonoid structure on `LowerSet α`.
- `PaperLib.CommPomonoid.natAddDay`, `PaperLib.ResiduatedCommPomonoid.intAddDay`,
  `PaperLib.ResiduatedCommPomonoid.boolAndDay`: concrete Day convolution models on `LowerSet ℕ`,
  `LowerSet ℤ`, and `LowerSet Bool`.

## Main results

- `PaperLib.Pomonoid.dayMul_le_iff`, `PaperLib.Pomonoid.dayMul_iic`,
  `PaperLib.Pomonoid.dayOne_eq_iic`, `PaperLib.Pomonoid.dayMul_eq_lowerClosure`,
  `PaperLib.Pomonoid.dayMul_eq_iSup_iic`: strict monoidality of `LowerSet.Iic` and
  lower-closure/supremum formulas for Day convolution.
- `PaperLib.Pomonoid.dayMul_le_iff_le_dayLdiv`, `PaperLib.Pomonoid.dayMul_le_iff_le_dayRdiv`,
  `PaperLib.Pomonoid.galoisConnection_dayMul_left`,
  `PaperLib.Pomonoid.galoisConnection_dayMul_right`, `PaperLib.Pomonoid.dayLdiv_dayLdiv`,
  `PaperLib.Pomonoid.dayRdiv_dayRdiv`, `PaperLib.Pomonoid.dayRdiv_dayLdiv_comm`: Galois connections
  and residuation calculus for non-commutative Day residuals.
- `PaperLib.Pomonoid.dayMul_sSup_left`, `PaperLib.Pomonoid.dayMul_sSup_right`,
  `PaperLib.Pomonoid.dayMul_sup_left`, `PaperLib.Pomonoid.dayMul_sup_right`,
  `PaperLib.Pomonoid.dayMul_comm_iff`, `PaperLib.Pomonoid.exists_commPomonoid_day_iff`: complete
  join preservation and commutativity reflection.
- `PaperLib.ResiduatedCommPomonoid.dayHimp_iic_iic`: preservation of residuals under `LowerSet.Iic`.
- `PaperLib.IsDuoidal.day`, `PaperLib.IsDuoidal.day_iff`: preservation and reflection of duoidality
  under Day convolution.
- `PaperLib.CommPomonoid.natAdd_dayHimp_iic_iic`, `PaperLib.IsDuoidal.bool_or_day_ne_sup`,
  `PaperLib.IsDuoidal.not_isDuoidal_inf_sup_day_bool`: explicit model computations and separation
  checks.

## References

* B. Day, *On closed categories of functors*, Reports of the Midwest Category Seminar IV, Lecture
  Notes in Mathematics, vol. 137, Springer, 1970, pp. 1–38.
* T. Booker and R. Street, *Tannaka duality and convolution for duoidal categories*, Theory and
  Applications of Categories 28 (2013), 166–205.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, vol. 151, Elsevier,
  2007.
-/

public section

namespace PaperLib

/-! ### Principal Lower-Set Order Embedding -/

namespace LowerSet

section PrincipalEmbedding

/-- Principal lower-set map `a ↦ LowerSet.Iic a` packaged as an order embedding
`α ↪o LowerSet α`. -/
@[expose]
def iicOrderEmbedding (α : Type*) [PartialOrder α] : α ↪o _root_.LowerSet α where
  toFun := _root_.LowerSet.Iic
  inj' := _root_.LowerSet.Iic_injective
  map_rel_iff' := by simp

/-- Definitional constructor presentation of `LowerSet.iicOrderEmbedding`. -/
lemma iicOrderEmbedding_def (α : Type*) [PartialOrder α] :
    iicOrderEmbedding α =
      ⟨⟨_root_.LowerSet.Iic, _root_.LowerSet.Iic_injective⟩,
        _root_.LowerSet.Iic_le.trans _root_.LowerSet.mem_Iic_iff⟩ :=
  rfl

/-- Coercion of `LowerSet.iicOrderEmbedding α` to a function is `LowerSet.Iic`. -/
@[grind =] lemma coe_iicOrderEmbedding (α : Type*) [PartialOrder α] :
    ⇑(iicOrderEmbedding α) = _root_.LowerSet.Iic := rfl

/-- Evaluation of `LowerSet.iicOrderEmbedding α` at `a : α`. -/
@[simp, grind =] lemma iicOrderEmbedding_apply (α : Type*) [PartialOrder α] (a : α) :
    iicOrderEmbedding α a = _root_.LowerSet.Iic a := rfl

end PrincipalEmbedding

end LowerSet

/-! ### Day Convolution Pomonoid and Non-Commutative Residuals -/

namespace Pomonoid

section DayConvolution

variable {α : Type*} [PartialOrder α] (M : Pomonoid α)

/-- Day convolution product of two lower sets `F, G : LowerSet α` with respect to a pomonoid
`M : Pomonoid α`: the downward closure `{z | ∃ x ∈ F, ∃ y ∈ G, z ≤ M.mul x y}`. -/
@[expose]
def dayMul (F G : LowerSet α) : LowerSet α where
  carrier := {z : α | ∃ x ∈ F, ∃ y ∈ G, z ≤ M.mul x y}
  lower' _ _ hba hax := by
    obtain ⟨x, hx, y, hy, hle⟩ := hax
    exact ⟨x, hx, y, hy, hba.trans hle⟩

/-- Definitional presentation of `Pomonoid.dayMul`. -/
lemma dayMul_def (F G : LowerSet α) :
    M.dayMul F G =
      ⟨{z : α | ∃ x ∈ F, ∃ y ∈ G, z ≤ M.mul x y},
        fun _ _ hba ⟨x, hx, y, hy, hle⟩ ↦ ⟨x, hx, y, hy, hba.trans hle⟩⟩ :=
  rfl

/-- Underlying carrier set of `M.dayMul F G`. -/
@[simp, grind =] lemma coe_dayMul (F G : LowerSet α) :
    (M.dayMul F G : Set α) = {z : α | ∃ x ∈ F, ∃ y ∈ G, z ≤ M.mul x y} := rfl

/-- Membership criterion for Day convolution `M.dayMul F G`. -/
@[simp, grind =] lemma mem_dayMul {F G : LowerSet α} {z : α} :
    z ∈ M.dayMul F G ↔ ∃ x ∈ F, ∃ y ∈ G, z ≤ M.mul x y := Iff.rfl

/-- Day convolution unit `M.dayOne` on `LowerSet α`: the principal lower set
`LowerSet.Iic M.one`. -/
@[expose]
def dayOne : LowerSet α := LowerSet.Iic M.one

/-- Definitional presentation of `Pomonoid.dayOne`. -/
lemma dayOne_def : M.dayOne = LowerSet.Iic M.one := rfl

/-- Equality of `M.dayOne` with the principal lower set `LowerSet.Iic M.one`. -/
lemma dayOne_eq_iic : M.dayOne = LowerSet.Iic M.one := rfl

/-- Underlying carrier set of `M.dayOne`. -/
@[simp, grind =] lemma coe_dayOne : (M.dayOne : Set α) = Set.Iic M.one := rfl

/-- Membership criterion for the Day convolution unit `M.dayOne`. -/
@[simp, grind =] lemma mem_dayOne {z : α} : z ∈ M.dayOne ↔ z ≤ M.one := Iff.rfl

/-- Products of elements from `F` and `G` lie in `M.dayMul F G`. -/
lemma mul_mem_dayMul {F G : LowerSet α} {x y : α} (hx : x ∈ F) (hy : y ∈ G) :
    M.mul x y ∈ M.dayMul F G :=
  ⟨x, hx, y, hy, le_rfl⟩

/-- Bimonotonicity of Day convolution `M.dayMul`. -/
lemma dayMul_mono {F₁ F₂ G₁ G₂ : LowerSet α} (hF : F₁ ≤ F₂) (hG : G₁ ≤ G₂) :
    M.dayMul F₁ G₁ ≤ M.dayMul F₂ G₂ := by
  rintro z ⟨x, hx, y, hy, hz⟩
  exact ⟨x, hF hx, y, hG hy, hz⟩

/-- Monotonicity of `M.dayMul` in the left argument. -/
lemma dayMul_mono_left {F₁ F₂ : LowerSet α} (hF : F₁ ≤ F₂) (G : LowerSet α) :
    M.dayMul F₁ G ≤ M.dayMul F₂ G :=
  M.dayMul_mono hF le_rfl

/-- Monotonicity of `M.dayMul` in the right argument. -/
lemma dayMul_mono_right (F : LowerSet α) {G₁ G₂ : LowerSet α} (hG : G₁ ≤ G₂) :
    M.dayMul F G₁ ≤ M.dayMul F G₂ :=
  M.dayMul_mono le_rfl hG

/-- Inclusion characterization of Day convolution: `M.dayMul F G ≤ H` iff `M.mul x y ∈ H` for all
`x ∈ F` and `y ∈ G`. -/
lemma dayMul_le_iff {F G H : LowerSet α} :
    M.dayMul F G ≤ H ↔ ∀ x ∈ F, ∀ y ∈ G, M.mul x y ∈ H := by
  refine ⟨fun h x hx y hy ↦ h (M.mul_mem_dayMul hx hy), fun h z hz ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hzx⟩ := hz
  exact H.lower hzx (h x hx y hy)

/-- Associativity of Day convolution `M.dayMul`. -/
lemma dayMul_assoc (F G H : LowerSet α) :
    M.dayMul (M.dayMul F G) H = M.dayMul F (M.dayMul G H) := by
  refine SetLike.ext fun w ↦ ?_
  simp only [mem_dayMul]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, huxy⟩, z, hz, hwuz⟩
    refine ⟨x, hx, M.mul y z, ⟨y, hy, z, hz, le_rfl⟩, ?_⟩
    exact hwuz.trans ((M.mul_le_mul_left huxy z).trans (M.mul_assoc x y z).le)
  · rintro ⟨x, hx, v, ⟨y, hy, z, hz, hvyz⟩, hwxv⟩
    refine ⟨M.mul x y, ⟨x, hx, y, hy, le_rfl⟩, z, hz, ?_⟩
    exact hwxv.trans ((M.mul_le_mul_right x hvyz).trans (M.mul_assoc x y z).symm.le)

/-- Left unit law for Day convolution `M.dayMul`. -/
@[simp, grind =] lemma dayMul_one_left (F : LowerSet α) : M.dayMul M.dayOne F = F := by
  refine SetLike.ext fun z ↦ ?_
  simp only [mem_dayMul, mem_dayOne]
  constructor
  · rintro ⟨e, he, x, hx, hzx⟩
    exact F.lower (hzx.trans ((M.mul_le_mul_left he x).trans (M.one_mul x).le)) hx
  · intro hz
    exact ⟨M.one, le_rfl, z, hz, (M.one_mul z).symm.le⟩

/-- Right unit law for Day convolution `M.dayMul`. -/
@[simp, grind =] lemma dayMul_one_right (F : LowerSet α) : M.dayMul F M.dayOne = F := by
  refine SetLike.ext fun z ↦ ?_
  simp only [mem_dayMul, mem_dayOne]
  constructor
  · rintro ⟨x, hx, e, he, hzx⟩
    exact F.lower (hzx.trans ((M.mul_le_mul_right x he).trans (M.mul_one x).le)) hx
  · intro hz
    exact ⟨z, hz, M.one, le_rfl, (M.mul_one z).symm.le⟩

/-- Day convolution pomonoid `M.day` on `LowerSet α`. -/
@[expose]
def day : Pomonoid (LowerSet α) where
  mul := M.dayMul
  one := M.dayOne
  mul_assoc' := M.dayMul_assoc
  one_mul' := M.dayMul_one_left
  mul_one' := M.dayMul_one_right
  mul_le_mul' h₁ h₂ := M.dayMul_mono h₁ h₂

/-- Multiplication in `M.day` is `M.dayMul`. -/
@[simp, grind =] lemma day_mul (F G : LowerSet α) : M.day.mul F G = M.dayMul F G := rfl

/-- Unit in `M.day` is `M.dayOne`. -/
@[simp, grind =] lemma day_one : M.day.one = M.dayOne := rfl

/-- Strict monoidality of `LowerSet.Iic` for multiplication:
`M.dayMul (LowerSet.Iic x) (LowerSet.Iic y) = LowerSet.Iic (M.mul x y)`. -/
@[simp, grind =] theorem dayMul_iic (x y : α) :
    M.dayMul (LowerSet.Iic x) (LowerSet.Iic y) = LowerSet.Iic (M.mul x y) := by
  refine SetLike.ext fun z ↦ ?_
  simp only [mem_dayMul, LowerSet.mem_Iic_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hz⟩
    exact hz.trans (M.mul_le_mul ha hb)
  · intro hz
    exact ⟨x, le_rfl, y, le_rfl, hz⟩

/-- Strict monoidality of `LowerSet.iicOrderEmbedding` for multiplication. -/
theorem dayMul_iicOrderEmbedding (x y : α) :
    M.dayMul (LowerSet.iicOrderEmbedding α x) (LowerSet.iicOrderEmbedding α y) =
      LowerSet.iicOrderEmbedding α (M.mul x y) :=
  M.dayMul_iic x y

/-- Strict monoidality of `LowerSet.iicOrderEmbedding` for the unit. -/
theorem dayOne_eq_iicOrderEmbedding : M.dayOne = LowerSet.iicOrderEmbedding α M.one := rfl

/-- Day convolution expressed as the lower closure of the pointwise product image. -/
theorem dayMul_eq_lowerClosure (F G : LowerSet α) :
    M.dayMul F G = lowerClosure (Set.image2 M.mul (F : Set α) (G : Set α)) := by
  refine SetLike.ext fun z ↦ ?_
  simp only [mem_dayMul, mem_lowerClosure, Set.mem_image2, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    exact ⟨M.mul x y, ⟨x, hx, y, hy, rfl⟩, hz⟩
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, hz⟩
    exact ⟨x, hx, y, hy, hz⟩

/-- Day convolution expressed as an indexed join of principal lower sets. -/
theorem dayMul_eq_iSup_iic (F G : LowerSet α) :
    M.dayMul F G = ⨆ x ∈ (F : Set α), ⨆ y ∈ (G : Set α), LowerSet.Iic (M.mul x y) := by
  refine SetLike.ext fun z ↦ ?_
  simp only [mem_dayMul, LowerSet.mem_iSup_iff, LowerSet.mem_Iic_iff, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hx, y, hy, hz⟩,
    fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hx, y, hy, hz⟩⟩

end DayConvolution

section NonCommResiduals

variable {α : Type*} [PartialOrder α] (M : Pomonoid α)

/-- Left Day residual `M.dayLdiv F G = {y | ∀ x ∈ F, M.mul x y ∈ G}`, right adjoint to
`M.dayMul F`. -/
@[expose]
def dayLdiv (F G : LowerSet α) : LowerSet α where
  carrier := {y : α | ∀ x ∈ F, M.mul x y ∈ G}
  lower' _ _ hyy' hy x hx := G.lower (M.mul_le_mul_right x hyy') (hy x hx)

/-- Definitional presentation of `Pomonoid.dayLdiv`. -/
lemma dayLdiv_def (F G : LowerSet α) :
    M.dayLdiv F G =
      ⟨{y : α | ∀ x ∈ F, M.mul x y ∈ G},
        fun _ _ hyy' hy x hx ↦ G.lower (M.mul_le_mul_right x hyy') (hy x hx)⟩ :=
  rfl

/-- Underlying carrier set of `M.dayLdiv F G`. -/
@[simp, grind =] lemma coe_dayLdiv (F G : LowerSet α) :
    (M.dayLdiv F G : Set α) = {y : α | ∀ x ∈ F, M.mul x y ∈ G} := rfl

/-- Membership criterion for the left Day residual `M.dayLdiv F G`. -/
@[simp, grind =] lemma mem_dayLdiv {F G : LowerSet α} {y : α} :
    y ∈ M.dayLdiv F G ↔ ∀ x ∈ F, M.mul x y ∈ G := Iff.rfl

/-- Right Day residual `M.dayRdiv F G = {x | ∀ y ∈ G, M.mul x y ∈ F}`, right adjoint to
`(M.dayMul · G)`. -/
@[expose]
def dayRdiv (F G : LowerSet α) : LowerSet α where
  carrier := {x : α | ∀ y ∈ G, M.mul x y ∈ F}
  lower' _ _ hxx' hx y hy := F.lower (M.mul_le_mul_left hxx' y) (hx y hy)

/-- Definitional presentation of `Pomonoid.dayRdiv`. -/
lemma dayRdiv_def (F G : LowerSet α) :
    M.dayRdiv F G =
      ⟨{x : α | ∀ y ∈ G, M.mul x y ∈ F},
        fun _ _ hxx' hx y hy ↦ F.lower (M.mul_le_mul_left hxx' y) (hx y hy)⟩ :=
  rfl

/-- Underlying carrier set of `M.dayRdiv F G`. -/
@[simp, grind =] lemma coe_dayRdiv (F G : LowerSet α) :
    (M.dayRdiv F G : Set α) = {x : α | ∀ y ∈ G, M.mul x y ∈ F} := rfl

/-- Membership criterion for the right Day residual `M.dayRdiv F G`. -/
@[simp, grind =] lemma mem_dayRdiv {F G : LowerSet α} {x : α} :
    x ∈ M.dayRdiv F G ↔ ∀ y ∈ G, M.mul x y ∈ F := Iff.rfl

/-- Left residuation equivalence for Day convolution: `M.dayMul F G ≤ H ↔ G ≤ M.dayLdiv F H`. -/
theorem dayMul_le_iff_le_dayLdiv (F G H : LowerSet α) :
    M.dayMul F G ≤ H ↔ G ≤ M.dayLdiv F H := by
  rw [M.dayMul_le_iff]
  exact ⟨fun h y hy x hx ↦ h x hx y hy, fun h x hx y hy ↦ h hy x hx⟩

/-- Right residuation equivalence for Day convolution: `M.dayMul F G ≤ H ↔ F ≤ M.dayRdiv H G`. -/
theorem dayMul_le_iff_le_dayRdiv (F G H : LowerSet α) :
    M.dayMul F G ≤ H ↔ F ≤ M.dayRdiv H G :=
  M.dayMul_le_iff

/-- Left Day multiplication and left Day division form a Galois connection on `LowerSet α`. -/
theorem galoisConnection_dayMul_left (F : LowerSet α) :
    GaloisConnection (M.dayMul F) (M.dayLdiv F) :=
  fun G H ↦ M.dayMul_le_iff_le_dayLdiv F G H

/-- Right Day multiplication and right Day division form a Galois connection on `LowerSet α`. -/
theorem galoisConnection_dayMul_right (G : LowerSet α) :
    GaloisConnection (fun F ↦ M.dayMul F G) (fun H ↦ M.dayRdiv H G) :=
  fun F H ↦ M.dayMul_le_iff_le_dayRdiv F G H

/-- Left modus ponens (counit): `M.dayMul F (M.dayLdiv F G) ≤ G`. -/
@[simp] lemma dayMul_dayLdiv_le (F G : LowerSet α) : M.dayMul F (M.dayLdiv F G) ≤ G :=
  (M.galoisConnection_dayMul_left F).l_u_le G

/-- Right modus ponens (counit): `M.dayMul (M.dayRdiv F G) G ≤ F`. -/
@[simp] lemma dayRdiv_dayMul_le (F G : LowerSet α) : M.dayMul (M.dayRdiv F G) G ≤ F :=
  (M.galoisConnection_dayMul_right G).l_u_le F

/-- Unit of left Day residuation: `G ≤ M.dayLdiv F (M.dayMul F G)`. -/
lemma le_dayLdiv_dayMul (F G : LowerSet α) : G ≤ M.dayLdiv F (M.dayMul F G) :=
  (M.galoisConnection_dayMul_left F).le_u_l G

/-- Unit of right Day residuation: `F ≤ M.dayRdiv (M.dayMul F G) G`. -/
lemma le_dayRdiv_dayMul (F G : LowerSet α) : F ≤ M.dayRdiv (M.dayMul F G) G :=
  (M.galoisConnection_dayMul_right G).le_u_l F

/-- Antitonicity of `M.dayLdiv` in the first argument. -/
lemma dayLdiv_anti_left {F₁ F₂ : LowerSet α} (h : F₁ ≤ F₂) (G : LowerSet α) :
    M.dayLdiv F₂ G ≤ M.dayLdiv F₁ G :=
  (M.dayMul_le_iff_le_dayLdiv F₁ _ G).mp
    ((M.dayMul_mono_left h (M.dayLdiv F₂ G)).trans (M.dayMul_dayLdiv_le F₂ G))

/-- Monotonicity of `M.dayLdiv` in the second argument. -/
lemma dayLdiv_mono_right (F : LowerSet α) {G₁ G₂ : LowerSet α} (h : G₁ ≤ G₂) :
    M.dayLdiv F G₁ ≤ M.dayLdiv F G₂ :=
  (M.galoisConnection_dayMul_left F).monotone_u h

/-- Monotonicity of `M.dayRdiv` in the first argument. -/
lemma dayRdiv_mono_left {F₁ F₂ : LowerSet α} (h : F₁ ≤ F₂) (G : LowerSet α) :
    M.dayRdiv F₁ G ≤ M.dayRdiv F₂ G :=
  (M.galoisConnection_dayMul_right G).monotone_u h

/-- Antitonicity of `M.dayRdiv` in the second argument. -/
lemma dayRdiv_anti_right (F : LowerSet α) {G₁ G₂ : LowerSet α} (h : G₁ ≤ G₂) :
    M.dayRdiv F G₂ ≤ M.dayRdiv F G₁ :=
  (M.dayMul_le_iff_le_dayRdiv _ G₁ F).mp
    ((M.dayMul_mono_right (M.dayRdiv F G₂) h).trans (M.dayRdiv_dayMul_le F G₂))

/-- Left division by the Day unit is the identity. -/
@[simp, grind =] lemma dayLdiv_one_left (G : LowerSet α) : M.dayLdiv M.dayOne G = G :=
  le_antisymm (by simpa using M.dayMul_dayLdiv_le M.dayOne G)
    ((M.dayMul_le_iff_le_dayLdiv M.dayOne G G).mp (by simp))

/-- Right division by the Day unit is the identity. -/
@[simp, grind =] lemma dayRdiv_one_right (F : LowerSet α) : M.dayRdiv F M.dayOne = F :=
  le_antisymm (by simpa using M.dayRdiv_dayMul_le F M.dayOne)
    ((M.dayMul_le_iff_le_dayRdiv F M.dayOne F).mp (by simp))

/-- Currying identity for left Day division: `M.dayLdiv F (M.dayLdiv G H) = M.dayLdiv
(M.dayMul G F) H`. -/
theorem dayLdiv_dayLdiv (F G H : LowerSet α) :
    M.dayLdiv F (M.dayLdiv G H) = M.dayLdiv (M.dayMul G F) H := by
  apply le_antisymm
  · rw [← M.dayMul_le_iff_le_dayLdiv, M.dayMul_assoc, M.dayMul_le_iff_le_dayLdiv]
    exact M.dayMul_dayLdiv_le F (M.dayLdiv G H)
  · rw [← M.dayMul_le_iff_le_dayLdiv, ← M.dayMul_le_iff_le_dayLdiv, ← M.dayMul_assoc]
    exact M.dayMul_dayLdiv_le (M.dayMul G F) H

/-- Currying identity for right Day division: `M.dayRdiv (M.dayRdiv F G) H = M.dayRdiv F
(M.dayMul H G)`. -/
theorem dayRdiv_dayRdiv (F G H : LowerSet α) :
    M.dayRdiv (M.dayRdiv F G) H = M.dayRdiv F (M.dayMul H G) := by
  apply le_antisymm
  · rw [← M.dayMul_le_iff_le_dayRdiv, ← M.dayMul_assoc, M.dayMul_le_iff_le_dayRdiv]
    exact M.dayRdiv_dayMul_le (M.dayRdiv F G) H
  · rw [← M.dayMul_le_iff_le_dayRdiv, ← M.dayMul_le_iff_le_dayRdiv, M.dayMul_assoc]
    exact M.dayRdiv_dayMul_le F (M.dayMul H G)

/-- Commutation law between left and right Day divisions. -/
theorem dayRdiv_dayLdiv_comm (F G H : LowerSet α) :
    M.dayLdiv F (M.dayRdiv G H) = M.dayRdiv (M.dayLdiv F G) H := by
  apply le_antisymm
  · rw [← M.dayMul_le_iff_le_dayRdiv, ← M.dayMul_le_iff_le_dayLdiv, ← M.dayMul_assoc,
      M.dayMul_le_iff_le_dayRdiv]
    exact M.dayMul_dayLdiv_le F (M.dayRdiv G H)
  · rw [← M.dayMul_le_iff_le_dayLdiv, ← M.dayMul_le_iff_le_dayRdiv, M.dayMul_assoc,
      M.dayMul_le_iff_le_dayLdiv]
    exact M.dayRdiv_dayMul_le (M.dayLdiv F G) H

/-- Left Day division preserves `⊤` in the second argument. -/
@[simp, grind =] lemma dayLdiv_top (F : LowerSet α) : M.dayLdiv F ⊤ = ⊤ :=
  (M.galoisConnection_dayMul_left F).u_top

/-- Left Day division from `⊥` equals `⊤`. -/
@[simp, grind =] lemma dayLdiv_bot_left (G : LowerSet α) : M.dayLdiv ⊥ G = ⊤ :=
  SetLike.ext fun y ↦ by simp

/-- Right Day division of `⊤` equals `⊤`. -/
@[simp, grind =] lemma top_dayRdiv (G : LowerSet α) : M.dayRdiv ⊤ G = ⊤ :=
  (M.galoisConnection_dayMul_right G).u_top

/-- Right Day division by `⊥` equals `⊤`. -/
@[simp, grind =] lemma dayRdiv_bot_right (F : LowerSet α) : M.dayRdiv F ⊥ = ⊤ :=
  SetLike.ext fun x ↦ by simp

/-- Left Day division preserves binary meets in the second argument. -/
@[simp, grind =] theorem dayLdiv_inf (F G₁ G₂ : LowerSet α) :
    M.dayLdiv F (G₁ ⊓ G₂) = M.dayLdiv F G₁ ⊓ M.dayLdiv F G₂ :=
  (M.galoisConnection_dayMul_left F).u_inf

/-- Right Day division preserves binary meets in the first argument. -/
@[simp, grind =] theorem inf_dayRdiv (F₁ F₂ G : LowerSet α) :
    M.dayRdiv (F₁ ⊓ F₂) G = M.dayRdiv F₁ G ⊓ M.dayRdiv F₂ G :=
  (M.galoisConnection_dayMul_right G).u_inf

/-- Left Day division converts binary joins in the first argument to binary meets. -/
@[simp, grind =] theorem sup_dayLdiv (F₁ F₂ G : LowerSet α) :
    M.dayLdiv (F₁ ⊔ F₂) G = M.dayLdiv F₁ G ⊓ M.dayLdiv F₂ G := by
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_dayLdiv, LowerSet.mem_sup_iff, LowerSet.mem_inf_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun h x hx ↦ hx.elim (fun hx₁ ↦ h.1 x hx₁) (fun hx₂ ↦ h.2 x hx₂)⟩

/-- Right Day division converts binary joins in the second argument to binary meets. -/
@[simp, grind =] theorem dayRdiv_sup (F G₁ G₂ : LowerSet α) :
    M.dayRdiv F (G₁ ⊔ G₂) = M.dayRdiv F G₁ ⊓ M.dayRdiv F G₂ := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_dayRdiv, LowerSet.mem_sup_iff, LowerSet.mem_inf_iff]
  exact ⟨fun h ↦ ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩,
    fun h y hy ↦ hy.elim (fun hy₁ ↦ h.1 y hy₁) (fun hy₂ ↦ h.2 y hy₂)⟩

/-- Left Day division distributes over arbitrary meets in the second argument. -/
theorem dayLdiv_sInf (F : LowerSet α) (S : Set (LowerSet α)) :
    M.dayLdiv F (sInf S) = ⨅ G ∈ S, M.dayLdiv F G := by
  simpa only [sInf_image] using (M.galoisConnection_dayMul_left F).u_sInf

/-- Right Day division distributes over arbitrary meets in the first argument. -/
theorem sInf_dayRdiv (S : Set (LowerSet α)) (G : LowerSet α) :
    M.dayRdiv (sInf S) G = ⨅ F ∈ S, M.dayRdiv F G := by
  simpa only [sInf_image] using (M.galoisConnection_dayMul_right G).u_sInf

/-- Left Day division converts arbitrary joins in the first argument to arbitrary meets. -/
theorem sSup_dayLdiv (S : Set (LowerSet α)) (G : LowerSet α) :
    M.dayLdiv (sSup S) G = ⨅ F ∈ S, M.dayLdiv F G := by
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_dayLdiv, LowerSet.mem_sSup_iff, LowerSet.mem_iInf_iff]
  exact ⟨fun h F hF x hx ↦ h x ⟨F, hF, hx⟩, fun h x ⟨F, hF, hx⟩ ↦ h F hF x hx⟩

/-- Right Day division converts arbitrary joins in the second argument to arbitrary meets. -/
theorem dayRdiv_sSup (F : LowerSet α) (S : Set (LowerSet α)) :
    M.dayRdiv F (sSup S) = ⨅ G ∈ S, M.dayRdiv F G := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_dayRdiv, LowerSet.mem_sSup_iff, LowerSet.mem_iInf_iff]
  exact ⟨fun h G hG y hy ↦ h y ⟨G, hG, hy⟩, fun h y ⟨G, hG, hy⟩ ↦ h G hG y hy⟩

end NonCommResiduals

section JoinPreservation

variable {α : Type*} [PartialOrder α] (M : Pomonoid α)

/-- Day convolution distributes over arbitrary suprema in the left argument. -/
theorem dayMul_sSup_left (S : Set (LowerSet α)) (G : LowerSet α) :
    M.dayMul (sSup S) G = ⨆ F ∈ S, M.dayMul F G := by
  simpa only [sSup_image] using (M.galoisConnection_dayMul_right G).l_sSup

/-- Day convolution distributes over arbitrary suprema in the right argument. -/
theorem dayMul_sSup_right (F : LowerSet α) (S : Set (LowerSet α)) :
    M.dayMul F (sSup S) = ⨆ G ∈ S, M.dayMul F G := by
  simpa only [sSup_image] using (M.galoisConnection_dayMul_left F).l_sSup

/-- Day convolution distributes over indexed suprema in the left argument. -/
theorem dayMul_iSup_left {ι : Sort*} (f : ι → LowerSet α) (G : LowerSet α) :
    M.dayMul (⨆ i, f i) G = ⨆ i, M.dayMul (f i) G :=
  (M.galoisConnection_dayMul_right G).l_iSup

/-- Day convolution distributes over indexed suprema in the right argument. -/
theorem dayMul_iSup_right {ι : Sort*} (F : LowerSet α) (g : ι → LowerSet α) :
    M.dayMul F (⨆ i, g i) = ⨆ i, M.dayMul F (g i) :=
  (M.galoisConnection_dayMul_left F).l_iSup

/-- Day convolution distributes over binary joins on the left. -/
@[simp, grind =] theorem dayMul_sup_left (F₁ F₂ G : LowerSet α) :
    M.dayMul (F₁ ⊔ F₂) G = M.dayMul F₁ G ⊔ M.dayMul F₂ G :=
  (M.galoisConnection_dayMul_right G).l_sup

/-- Day convolution distributes over binary joins on the right. -/
@[simp, grind =] theorem dayMul_sup_right (F G₁ G₂ : LowerSet α) :
    M.dayMul F (G₁ ⊔ G₂) = M.dayMul F G₁ ⊔ M.dayMul F G₂ :=
  (M.galoisConnection_dayMul_left F).l_sup

/-- Day convolution annihilates `⊥` on the left. -/
@[simp, grind =] theorem dayMul_bot_left (G : LowerSet α) : M.dayMul ⊥ G = ⊥ :=
  (M.galoisConnection_dayMul_right G).l_bot

/-- Day convolution annihilates `⊥` on the right. -/
@[simp, grind =] theorem dayMul_bot_right (F : LowerSet α) : M.dayMul F ⊥ = ⊥ :=
  (M.galoisConnection_dayMul_left F).l_bot

/-- Day convolution on `LowerSet α` is commutative if and only if `M.mul` is commutative. -/
theorem dayMul_comm_iff :
    (∀ F G : LowerSet α, M.dayMul F G = M.dayMul G F) ↔ ∀ x y : α, M.mul x y = M.mul y x := by
  refine ⟨fun h x y ↦ ?_, fun h F G ↦ ?_⟩
  · have heq := h (LowerSet.Iic x) (LowerSet.Iic y)
    rw [M.dayMul_iic, M.dayMul_iic] at heq
    exact LowerSet.Iic_injective heq
  · refine SetLike.ext fun z ↦ ?_
    simp only [mem_dayMul]
    exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨y, hy, x, hx, h x y ▸ hz⟩,
      fun ⟨y, hy, x, hx, hz⟩ ↦ ⟨x, hx, y, hy, h y x ▸ hz⟩⟩

/-- `M.day` extends to a `CommPomonoid (LowerSet α)` if and only if `M` extends to a
`CommPomonoid α`. -/
theorem exists_commPomonoid_day_iff :
    (∃ C : CommPomonoid (LowerSet α), C.toPomonoid = M.day) ↔
      ∃ C : CommPomonoid α, C.toPomonoid = M := by
  constructor
  · rintro ⟨C, hC⟩
    have hcomm : ∀ x y : α, M.mul x y = M.mul y x := by
      rw [← M.dayMul_comm_iff]
      intro F G
      simpa [hC] using C.mul_comm F G
    exact ⟨⟨M, hcomm⟩, rfl⟩
  · rintro ⟨C, rfl⟩
    refine ⟨⟨C.toPomonoid.day, ?_⟩, rfl⟩
    intro F G
    exact (C.toPomonoid.dayMul_comm_iff.mpr C.mul_comm) F G

end JoinPreservation

end Pomonoid

/-! ### Commutative Day Pomonoid and Residuals -/

namespace CommPomonoid

section ResiduatedDay

variable {α : Type*} [PartialOrder α] (C : CommPomonoid α)

/-- Day residual (linear implication) `C.dayHimp F G = {z | ∀ x ∈ F, C.mul x z ∈ G}` for a
commutative pomonoid `C : CommPomonoid α`. -/
@[expose]
def dayHimp (F G : LowerSet α) : LowerSet α where
  carrier := {z : α | ∀ x ∈ F, C.mul x z ∈ G}
  lower' _ _ hzz' hz x hx := G.lower (C.mul_le_mul_right x hzz') (hz x hx)

/-- Definitional presentation of `CommPomonoid.dayHimp`. -/
lemma dayHimp_def (F G : LowerSet α) :
    C.dayHimp F G =
      ⟨{z : α | ∀ x ∈ F, C.mul x z ∈ G},
        fun _ _ hzz' hz x hx ↦ G.lower (C.mul_le_mul_right x hzz') (hz x hx)⟩ :=
  rfl

/-- Underlying carrier set of `C.dayHimp F G`. -/
@[simp, grind =] lemma coe_dayHimp (F G : LowerSet α) :
    (C.dayHimp F G : Set α) = {z : α | ∀ x ∈ F, C.mul x z ∈ G} := rfl

/-- Membership criterion for `C.dayHimp F G`. -/
@[simp, grind =] lemma mem_dayHimp {F G : LowerSet α} {z : α} :
    z ∈ C.dayHimp F G ↔ ∀ x ∈ F, C.mul x z ∈ G := Iff.rfl

/-- `C.dayHimp F G` agrees definitionally with `C.toPomonoid.dayLdiv F G`. -/
lemma dayHimp_eq_dayLdiv (F G : LowerSet α) : C.dayHimp F G = C.toPomonoid.dayLdiv F G := rfl

/-- By commutativity, `C.dayHimp F G` coincides with `C.toPomonoid.dayRdiv G F`. -/
lemma dayHimp_eq_dayRdiv (F G : LowerSet α) : C.dayHimp F G = C.toPomonoid.dayRdiv G F := by
  refine SetLike.ext fun z ↦ ?_
  simp only [mem_dayHimp, Pomonoid.mem_dayRdiv]
  exact forall₂_congr fun x _ ↦ by rw [C.mul_comm]

/-- Commutativity of Day convolution `C.toPomonoid.dayMul`. -/
theorem dayMul_comm (F G : LowerSet α) :
    C.toPomonoid.dayMul F G = C.toPomonoid.dayMul G F :=
  (C.toPomonoid.dayMul_comm_iff.mpr C.mul_comm) F G

/-- Commutative Day pomonoid `C.day` on `LowerSet α`. -/
@[expose]
def day : CommPomonoid (LowerSet α) where
  __ := C.toPomonoid.day
  mul_comm' := C.dayMul_comm

/-- Underlying pomonoid of `C.day` is `C.toPomonoid.day`. -/
@[simp, grind =] lemma day_toPomonoid : C.day.toPomonoid = C.toPomonoid.day := rfl

/-- Multiplication in `C.day` is `C.toPomonoid.dayMul`. -/
@[grind =] lemma day_mul (F G : LowerSet α) : C.day.mul F G = C.toPomonoid.dayMul F G := rfl

/-- Unit in `C.day` is `C.toPomonoid.dayOne`. -/
@[grind =] lemma day_one : C.day.one = C.toPomonoid.dayOne := rfl

/-- Fundamental residuation adjunction for `C.dayHimp`:
`C.toPomonoid.dayMul H F ≤ G ↔ H ≤ C.dayHimp F G`. -/
theorem dayMul_le_iff_le_dayHimp (H F G : LowerSet α) :
    C.toPomonoid.dayMul H F ≤ G ↔ H ≤ C.dayHimp F G := by
  rw [C.dayMul_comm H F]
  exact C.toPomonoid.dayMul_le_iff_le_dayLdiv F H G

/-- Residuated commutative pomonoid `C.dayResiduated` on the complete lattice `LowerSet α`. -/
@[expose]
def dayResiduated : ResiduatedCommPomonoid (LowerSet α) where
  __ := C.day
  himp := C.dayHimp
  mul_le_iff_le_himp' := C.dayMul_le_iff_le_dayHimp

/-- Underlying commutative pomonoid of `C.dayResiduated` is `C.day`. -/
@[simp, grind =] lemma dayResiduated_toCommPomonoid :
    C.dayResiduated.toCommPomonoid = C.day := rfl

/-- Underlying pomonoid of `C.dayResiduated` is `C.toPomonoid.day`. -/
@[grind =] lemma dayResiduated_toPomonoid :
    C.dayResiduated.toPomonoid = C.toPomonoid.day := rfl

/-- Multiplication in `C.dayResiduated` is `C.toPomonoid.dayMul`. -/
@[grind =] lemma dayResiduated_mul (F G : LowerSet α) :
    C.dayResiduated.mul F G = C.toPomonoid.dayMul F G := rfl

/-- Unit in `C.dayResiduated` is `C.toPomonoid.dayOne`. -/
@[grind =] lemma dayResiduated_one :
    C.dayResiduated.one = C.toPomonoid.dayOne := rfl

/-- Residual in `C.dayResiduated` is `C.dayHimp`. -/
@[simp, grind =] lemma dayResiduated_himp (F G : LowerSet α) :
    C.dayResiduated.himp F G = C.dayHimp F G := rfl

/-- `C.dayHimp` preserves `⊤` in the second argument. -/
@[simp, grind =] lemma dayHimp_top (F : LowerSet α) : C.dayHimp F ⊤ = ⊤ :=
  C.toPomonoid.dayLdiv_top F

/-- `C.dayHimp` from `⊥` equals `⊤`. -/
@[simp, grind =] lemma dayHimp_bot_left (G : LowerSet α) : C.dayHimp ⊥ G = ⊤ :=
  C.toPomonoid.dayLdiv_bot_left G

/-- `C.dayHimp` distributes over arbitrary meets in the second argument. -/
theorem dayHimp_sInf_right (F : LowerSet α) (S : Set (LowerSet α)) :
    C.dayHimp F (sInf S) = ⨅ G ∈ S, C.dayHimp F G :=
  C.toPomonoid.dayLdiv_sInf F S

/-- `C.dayHimp` converts arbitrary joins in the first argument to arbitrary meets. -/
theorem sSup_dayHimp_left (S : Set (LowerSet α)) (G : LowerSet α) :
    C.dayHimp (sSup S) G = ⨅ F ∈ S, C.dayHimp F G :=
  C.toPomonoid.sSup_dayLdiv S G

end ResiduatedDay

end CommPomonoid

namespace ResiduatedCommPomonoid

variable {α : Type*} [PartialOrder α] (R : ResiduatedCommPomonoid α)

/-- When `R` is already a residuated commutative pomonoid, `LowerSet.Iic` preserves residuals:
`R.toCommPomonoid.dayHimp (LowerSet.Iic a) (LowerSet.Iic b) = LowerSet.Iic (R.himp a b)`. -/
@[simp, grind =] theorem dayHimp_iic_iic (a b : α) :
    R.toCommPomonoid.dayHimp (LowerSet.Iic a) (LowerSet.Iic b) = LowerSet.Iic (R.himp a b) := by
  refine SetLike.ext fun z ↦ ?_
  simp only [CommPomonoid.mem_dayHimp, LowerSet.mem_Iic_iff]
  constructor
  · intro h
    have haz : R.mul a z ≤ b := h a le_rfl
    rw [R.mul_comm] at haz
    exact (R.mul_le_iff_le_himp z a b).mp haz
  · intro hz x hxa
    exact (R.mul_le_mul_left hxa z).trans (by
      rw [R.mul_comm]
      exact (R.mul_le_iff_le_himp z a b).mpr hz)

end ResiduatedCommPomonoid

/-! ### Duoidal Preservation Under Day Convolution -/

namespace IsDuoidal

section Preservation

variable {α : Type*} [PartialOrder α]

/-- Day convolution preserves the duoidal relation: if `M₁` is duoidal over `M₂` on `α`, then
`M₁.day` is duoidal over `M₂.day` on `LowerSet α`. -/
theorem day {M₁ M₂ : Pomonoid α} (h : IsDuoidal M₁ M₂) : IsDuoidal M₁.day M₂.day where
  interchange W X Y Z := by
    intro a ha
    simp only [Pomonoid.day_mul] at ha ⊢
    obtain ⟨u, hu, v, hv, hauv⟩ := ha
    obtain ⟨w, hw, x, hx, huwx⟩ := hu
    obtain ⟨y, hy, z, hz, hvyz⟩ := hv
    refine ⟨M₁.mul w y, ⟨w, hw, y, hy, le_rfl⟩, M₁.mul x z, ⟨x, hx, z, hz, le_rfl⟩, ?_⟩
    exact hauv.trans ((M₁.mul_le_mul huwx hvyz).trans (h.interchange w x y z))
  one₂_mul_le := by
    simp only [Pomonoid.day_mul, Pomonoid.day_one, Pomonoid.dayOne_eq_iic, Pomonoid.dayMul_iic,
      LowerSet.Iic_le, LowerSet.mem_Iic_iff]
    exact h.one₂_mul_le
  one₁_le_seq := by
    simp only [Pomonoid.day_mul, Pomonoid.day_one, Pomonoid.dayOne_eq_iic, Pomonoid.dayMul_iic,
      LowerSet.Iic_le, LowerSet.mem_Iic_iff]
    exact h.one₁_le_seq
  one₁_le_one₂ := by
    simp only [Pomonoid.day_one, Pomonoid.dayOne_eq_iic, LowerSet.Iic_le, LowerSet.mem_Iic_iff]
    exact h.one₁_le_one₂

/-- Day convolution both preserves and reflects the duoidal relation: `IsDuoidal M₁.day M₂.day`
holds on `LowerSet α` if and only if `IsDuoidal M₁ M₂` holds on `α`. -/
theorem day_iff {M₁ M₂ : Pomonoid α} : IsDuoidal M₁.day M₂.day ↔ IsDuoidal M₁ M₂ := by
  refine ⟨fun h ↦ ?_, IsDuoidal.day⟩
  refine ⟨fun w x y z ↦ ?_, ?_, ?_, ?_⟩
  · have hinter := h.interchange (LowerSet.Iic w) (LowerSet.Iic x) (LowerSet.Iic y) (LowerSet.Iic z)
    simpa only [Pomonoid.day_mul, Pomonoid.dayMul_iic, LowerSet.Iic_le,
      LowerSet.mem_Iic_iff] using hinter
  · have h1 := h.one₂_mul_le
    simpa only [Pomonoid.day_mul, Pomonoid.day_one, Pomonoid.dayOne_eq_iic, Pomonoid.dayMul_iic,
      LowerSet.Iic_le, LowerSet.mem_Iic_iff] using h1
  · have h2 := h.one₁_le_seq
    simpa only [Pomonoid.day_mul, Pomonoid.day_one, Pomonoid.dayOne_eq_iic, Pomonoid.dayMul_iic,
      LowerSet.Iic_le, LowerSet.mem_Iic_iff] using h2
  · have h3 := h.one₁_le_one₂
    simpa only [Pomonoid.day_one, Pomonoid.dayOne_eq_iic, LowerSet.Iic_le,
      LowerSet.mem_Iic_iff] using h3

end Preservation

end IsDuoidal

/-! ### Concrete Benchmark Models and Sanity Checks -/

section ConcreteModels

namespace CommPomonoid

/-- Day convolution upgrades the non-residuated additive pomonoid `CommPomonoid.natAdd` on `ℕ` to
a residuated commutative pomonoid on the complete lattice `LowerSet ℕ`. -/
@[expose]
def natAddDay : ResiduatedCommPomonoid (LowerSet ℕ) := natAdd.dayResiduated

/-- Underlying commutative pomonoid of `CommPomonoid.natAddDay` is `natAdd.day`. -/
@[simp, grind =] lemma natAddDay_toCommPomonoid :
    natAddDay.toCommPomonoid = natAdd.day := rfl

/-- Residual in `CommPomonoid.natAddDay` is `natAdd.dayHimp`. -/
@[simp, grind =] lemma natAddDay_himp (F G : LowerSet ℕ) :
    natAddDay.himp F G = natAdd.dayHimp F G := rfl

/-- Explicit computation of `natAdd.dayHimp` on principal lower sets of `ℕ`: `⊥` when `b < a`,
and `LowerSet.Iic (b - a)` when `a ≤ b`. -/
theorem natAdd_dayHimp_iic_iic (a b : ℕ) :
    natAdd.dayHimp (LowerSet.Iic a) (LowerSet.Iic b) =
      if a ≤ b then LowerSet.Iic (b - a) else ⊥ := by
  split_ifs with hab
  · refine SetLike.ext fun z ↦ ?_
    simp only [mem_dayHimp, LowerSet.mem_Iic_iff, natAdd_toPomonoid,
      Pomonoid.ofOrderedAddMonoid_mul]
    constructor
    · intro h
      have haz : a + z ≤ b := h a le_rfl
      omega
    · intro hz x hxa
      omega
  · refine SetLike.ext fun z ↦ ?_
    simp only [mem_dayHimp, LowerSet.mem_Iic_iff, natAdd_toPomonoid,
      Pomonoid.ofOrderedAddMonoid_mul, LowerSet.notMem_bot, iff_false]
    intro h
    have haz : a + z ≤ b := h a le_rfl
    omega

/-- In `CommPomonoid.natAddDay`, the non-residuated obstruction `5 + z ≤ 2` on `ℕ` resolves cleanly
to the empty lower set `⊥`. -/
theorem natAdd_dayHimp_five_two :
    natAddDay.himp (LowerSet.Iic 5) (LowerSet.Iic 2) = ⊥ := by
  simp [natAdd_dayHimp_iic_iic]

/-- Positive residual witness in `CommPomonoid.natAddDay`: `(↓3) ⊸ (↓7) = (↓4)`. -/
theorem natAdd_dayHimp_three_seven :
    natAddDay.himp (LowerSet.Iic 3) (LowerSet.Iic 7) = LowerSet.Iic 4 := by
  simp [natAdd_dayHimp_iic_iic]

/-- Day convolution upgrades `CommPomonoid.natAdd` from non-residuated to residuated. -/
private theorem natAdd_dayResiduated_witness :
    (∃ R : ResiduatedCommPomonoid (LowerSet ℕ), R.toCommPomonoid = natAdd.day) ∧
      ¬ ∃ R : ResiduatedCommPomonoid ℕ, R.toCommPomonoid = natAdd :=
  ⟨⟨natAddDay, rfl⟩, not_exists_residuated_natAdd⟩

end CommPomonoid

namespace ResiduatedCommPomonoid

/-- Day residuated commutative pomonoid on `LowerSet ℤ` lifting `(ℤ, +, 0)`. -/
@[expose]
def intAddDay : ResiduatedCommPomonoid (LowerSet ℤ) :=
  intAdd.toCommPomonoid.dayResiduated

/-- Underlying commutative pomonoid of `ResiduatedCommPomonoid.intAddDay`. -/
@[simp, grind =] lemma intAddDay_toCommPomonoid :
    intAddDay.toCommPomonoid = intAdd.toCommPomonoid.day := rfl

/-- Residual in `ResiduatedCommPomonoid.intAddDay` is `intAdd.toCommPomonoid.dayHimp`. -/
@[simp, grind =] lemma intAddDay_himp (F G : LowerSet ℤ) :
    intAddDay.himp F G = intAdd.toCommPomonoid.dayHimp F G := rfl

/-- Day multiplication on principal lower sets of `ℤ` adds endpoints. -/
theorem intAdd_dayMul_iic (a b : ℤ) :
    intAddDay.mul (LowerSet.Iic a) (LowerSet.Iic b) = LowerSet.Iic (a + b) := by
  simp [intAddDay]

/-- Day residual on principal lower sets of `ℤ` computes `-a + b`. -/
theorem intAdd_dayHimp_iic (a b : ℤ) :
    intAddDay.himp (LowerSet.Iic a) (LowerSet.Iic b) = LowerSet.Iic (-a + b) := by
  have h := dayHimp_iic_iic intAdd a b
  simpa [intAddDay] using h

/-- Day residuated commutative pomonoid on the three-element lattice `LowerSet Bool` lifting
`StarAutonomousPoset.boolAnd`. -/
@[expose]
def boolAndDay : ResiduatedCommPomonoid (LowerSet Bool) :=
  StarAutonomousPoset.boolAnd.toCommPomonoid.dayResiduated

/-- Underlying commutative pomonoid of `ResiduatedCommPomonoid.boolAndDay`. -/
@[simp, grind =] lemma boolAndDay_toCommPomonoid :
    boolAndDay.toCommPomonoid = StarAutonomousPoset.boolAnd.toCommPomonoid.day := rfl

/-- Residual in `ResiduatedCommPomonoid.boolAndDay`. -/
@[simp, grind =] lemma boolAndDay_himp (F G : LowerSet Bool) :
    boolAndDay.himp F G = StarAutonomousPoset.boolAnd.toCommPomonoid.dayHimp F G := rfl

/-- Explicit check of `boolAndDay.himp` on principal lower sets of `Bool`. -/
theorem boolAndDay_himp_true_false :
    boolAndDay.himp (LowerSet.Iic true) (LowerSet.Iic false) = LowerSet.Iic false := by
  refine SetLike.ext fun z ↦ ?_
  simp only [boolAndDay_himp, CommPomonoid.mem_dayHimp,
    StarAutonomousPoset.boolAnd_toCommPomonoid, CommPomonoid.ofInf_toPomonoid,
    Pomonoid.ofInf_mul, LowerSet.mem_Iic_iff]
  exact ⟨fun h ↦ by simpa using h true le_rfl, fun hz _ _ ↦ inf_le_right.trans hz⟩

/-- Explicit check that `boolAndDay.himp (LowerSet.Iic false) (LowerSet.Iic false) = ⊤` on
`LowerSet Bool`. -/
theorem boolAndDay_himp_false_false :
    boolAndDay.himp (LowerSet.Iic false) (LowerSet.Iic false) = ⊤ := by
  refine SetLike.ext fun z ↦ ?_
  simp only [boolAndDay_himp, CommPomonoid.mem_dayHimp,
    StarAutonomousPoset.boolAnd_toCommPomonoid, CommPomonoid.ofInf_toPomonoid,
    Pomonoid.ofInf_mul, LowerSet.mem_Iic_iff, LowerSet.mem_top, iff_true]
  intro x hx
  exact inf_le_left.trans hx

/-- Explicit check that `boolAndDay.himp ⊥ ⊥ = ⊤`. -/
theorem boolAndDay_himp_bot_bot : boolAndDay.himp ⊥ ⊥ = ⊤ := by
  simp

end ResiduatedCommPomonoid

namespace IsDuoidal

/-- Lifting the join-over-meet duoidal pair on `Bool` via Day convolution gives a duoidal pair on
`LowerSet Bool` with strictly ordered units `(Pomonoid.ofSup Bool).day.one <
(Pomonoid.ofInf Bool).day.one`. -/
private theorem bool_or_and_day_witness :
    IsDuoidal (Pomonoid.ofSup Bool).day (Pomonoid.ofInf Bool).day ∧
      (Pomonoid.ofSup Bool).day.one < (Pomonoid.ofInf Bool).day.one := by
  refine ⟨IsDuoidal.day (IsDuoidal.join_duoidal_seq (Pomonoid.ofInf Bool)), ?_⟩
  change (Pomonoid.ofSup Bool).dayOne < (Pomonoid.ofInf Bool).dayOne
  rw [Pomonoid.dayOne_eq_iic, Pomonoid.dayOne_eq_iic]
  exact (LowerSet.iicOrderEmbedding Bool).strictMono
    (by decide : (Pomonoid.ofSup Bool).one < (Pomonoid.ofInf Bool).one)

/-- Day convolution of `(Pomonoid.ofSup Bool)` is genuinely distinct from `Pomonoid.ofSup
(LowerSet Bool)`, since `(Pomonoid.ofSup Bool).day` annihilates `⊥ = ∅`. -/
theorem bool_or_day_ne_sup :
    (Pomonoid.ofSup Bool).day.mul ⊥ (LowerSet.Iic false) ≠ (⊥ ⊔ LowerSet.Iic false) := by
  intro h
  have hmem : false ∈ (Pomonoid.ofSup Bool).day.mul ⊥ (LowerSet.Iic false) := by
    rw [h]
    exact LowerSet.mem_sup_iff.mpr (Or.inr (LowerSet.mem_Iic_iff.mpr le_rfl))
  simp at hmem

/-- Asymmetry witness on `LowerSet Bool`: `(Pomonoid.ofInf Bool).day` is not duoidal over
`(Pomonoid.ofSup Bool).day`. -/
theorem not_isDuoidal_inf_sup_day_bool :
    ¬ IsDuoidal (Pomonoid.ofInf Bool).day (Pomonoid.ofSup Bool).day := by
  intro h
  have hle : (Pomonoid.ofInf Bool).day.one ≤ (Pomonoid.ofSup Bool).day.one := h.one₁_le_one₂
  simp only [Pomonoid.day_one, Pomonoid.dayOne_eq_iic, LowerSet.Iic_le, LowerSet.mem_Iic_iff,
    Pomonoid.ofInf_one, Pomonoid.ofSup_one] at hle
  exact absurd hle (by decide)

/-- Lifting `IsDuoidal.orderHomComp_duoidal_meet` via Day convolution preserves duoidality, distinct
units, and non-commutativity of the endomorphism Day pomonoid on `LowerSet (Bool →o Bool)`. -/
private theorem orderHomComp_duoidal_meet_day_witness :
    IsDuoidal (Pomonoid.orderHomComp Bool).day (Pomonoid.ofInf (Bool →o Bool)).day ∧
      (Pomonoid.orderHomComp Bool).day.one ≠ (Pomonoid.ofInf (Bool →o Bool)).day.one ∧
      ¬ ∃ C : CommPomonoid (LowerSet (Bool →o Bool)),
        C.toPomonoid = (Pomonoid.orderHomComp Bool).day := by
  refine ⟨IsDuoidal.day orderHomComp_duoidal_meet.1, ?_, ?_⟩
  · intro h
    apply orderHomComp_duoidal_meet.2
    simp only [Pomonoid.day_one, Pomonoid.dayOne_eq_iic] at h
    exact LowerSet.Iic_injective h
  · rw [Pomonoid.exists_commPomonoid_day_iff]
    exact Pomonoid.not_comm_orderHomComp_bool

end IsDuoidal

end ConcreteModels

end PaperLib
