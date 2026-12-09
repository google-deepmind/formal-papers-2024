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

public import PaperLib.Logic.Intuitionistic.Lindenbaum

import PaperLib.Logic.Intuitionistic.G4ip
import PaperLib.Logic.Intuitionistic.Intermediate

/-!
# Uniform Post-Interpolation for Intuitionistic and Classical Propositional Logic (Pitts's Theorem)

Uniform post-interpolation predicates (`IntFormula.IsIntUniformPostInterpolant`,
`IntFormula.IsClassicUniformPostInterpolant`) with uniqueness up to provable bi-implication,
transitivity, and congruence; semantic elimination for classical uniform post-interpolation
(`ClassicIntProvable.exists_uniformPostInterpolant`); and a constructive proof of Pitts's Theorem
(1992) establishing uniform post-interpolation for intuitionistic propositional logic
(`IntProvable.exists_uniformPostInterpolant`) via Dyckhoff's contraction-free sequent calculus
`IntFormula.G4ip`, Dershowitz–Manna multiset termination, and Pitts's mutually recursive
existential/universal approximations, together with concrete witnesses separating intuitionistic
and classical uniform post-interpolants.

## Main declarations

- `IntFormula.IsIntUniformPostInterpolant`, `IntFormula.isIntUniformPostInterpolant_def`,
  `IntFormula.isIntUniformPostInterpolant_iff`, `IntFormula.IsIntUniformPostInterpolant.biimp`,
  `IntFormula.IsIntUniformPostInterpolant.trans`,
  `IntFormula.IsIntUniformPostInterpolant.of_biimp`,
  `IntFormula.IsIntUniformPostInterpolant.congr_biimp`,
  `IntFormula.IsIntUniformPostInterpolant.of_varSet_subset`.
- `IntFormula.IsClassicUniformPostInterpolant`, `IntFormula.isClassicUniformPostInterpolant_def`,
  `IntFormula.isClassicUniformPostInterpolant_iff`,
  `IntFormula.IsClassicUniformPostInterpolant.biimp`,
  `IntFormula.IsClassicUniformPostInterpolant.trans`,
  `IntFormula.IsClassicUniformPostInterpolant.of_biimp`,
  `IntFormula.IsClassicUniformPostInterpolant.congr_biimp`,
  `IntFormula.IsClassicUniformPostInterpolant.of_varSet_subset`.
- `ClassicIntProvable.exists_uniformPostInterpolant`, `IntFormula.classicUniformPostInterpolant`,
  `IntFormula.classicUniformPostInterpolant_spec`.
- `IntProvable.exists_uniformPostInterpolant`, `IntFormula.intUniformPostInterpolant`,
  `IntFormula.intUniformPostInterpolant_spec`.
- `IntFormula.isIntUniformPostInterpolant_and_left`,
  `IntFormula.isClassicUniformPostInterpolant_and_left`,
  `IntFormula.isIntUniformPostInterpolant_cases_doubleNeg`,
  `IntFormula.isClassicUniformPostInterpolant_cases`,
  `IntFormula.not_isIntUniformPostInterpolant_cases_var`.
-/

universe u

@[expose] public section

/-! ### Uniform Post-Interpolant Predicates and Basic Properties -/

namespace IntFormula
section UniformPostInterpolantAPI
variable {P : Type u} {S S₁ S₂ : Set P} {φ φ₁ φ₂ ψ ψ₁ ψ₂ : IntFormula P}

/-- `ψ` is an intuitionistic uniform post-interpolant of `φ` over the allowed atom set `S`:
its variables lie in `S`, `∅ ⊢_IPC φ → ψ`, and every `S`-formula `χ` intuitionistically implied
by `φ` is already intuitionistically implied by `ψ`. -/
def IsIntUniformPostInterpolant (S : Set P) (φ ψ : IntFormula P) : Prop :=
  ψ.varSet ⊆ S ∧ IntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ∧
    ∀ χ : IntFormula P, χ.varSet ⊆ S →
      IntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
      IntProvable (∅ : Set (IntFormula P)) (ψ.imp χ)

/-- Definitional unfolding of `IntFormula.IsIntUniformPostInterpolant`. -/
lemma isIntUniformPostInterpolant_def (S : Set P) (φ ψ : IntFormula P) :
    IsIntUniformPostInterpolant S φ ψ =
      (ψ.varSet ⊆ S ∧ IntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ∧
        ∀ χ : IntFormula P, χ.varSet ⊆ S →
          IntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
          IntProvable (∅ : Set (IntFormula P)) (ψ.imp χ)) := rfl

/-- Characterization of `IntFormula.IsIntUniformPostInterpolant`. -/
lemma isIntUniformPostInterpolant_iff :
    φ.IsIntUniformPostInterpolant S ψ ↔
      ψ.varSet ⊆ S ∧ IntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ∧
        ∀ χ : IntFormula P, χ.varSet ⊆ S →
          IntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
          IntProvable (∅ : Set (IntFormula P)) (ψ.imp χ) := Iff.rfl

/-- Uniqueness up to intuitionistic provable bi-implication of uniform post-interpolants. -/
theorem IsIntUniformPostInterpolant.biimp (h₁ : φ.IsIntUniformPostInterpolant S ψ₁)
    (h₂ : φ.IsIntUniformPostInterpolant S ψ₂) :
    IntProvable (∅ : Set (IntFormula P)) (ψ₁.biimp ψ₂) :=
  IntProvable.and_intro (h₁.2.2 ψ₂ h₂.1 h₂.2.1) (h₂.2.2 ψ₁ h₁.1 h₁.2.1)

/-- Transitivity of intuitionistic uniform post-interpolation along decreasing atom sets
`S₂ ⊆ S₁`. -/
theorem IsIntUniformPostInterpolant.trans (hS : S₂ ⊆ S₁)
    (h₁ : φ.IsIntUniformPostInterpolant S₁ ψ₁) (h₂ : ψ₁.IsIntUniformPostInterpolant S₂ ψ₂) :
    φ.IsIntUniformPostInterpolant S₂ ψ₂ :=
  ⟨h₂.1, h₁.2.1.imp_trans h₂.2.1, fun χ hχ hφχ ↦ h₂.2.2 χ hχ (h₁.2.2 χ (hχ.trans hS) hφχ)⟩

/-- Intuitionistic uniform post-interpolants are preserved under intuitionistic provable
bi-implication on the source formula. -/
theorem IsIntUniformPostInterpolant.of_biimp
    (hbi : IntProvable (∅ : Set (IntFormula P)) (φ₁.biimp φ₂))
    (h : φ₁.IsIntUniformPostInterpolant S ψ) : φ₂.IsIntUniformPostInterpolant S ψ :=
  ⟨h.1, hbi.and_elim_right.imp_trans h.2.1,
    fun χ hχ hφ₂χ ↦ h.2.2 χ hχ (hbi.and_elim_left.imp_trans hφ₂χ)⟩

/-- Congruence of `IntFormula.IsIntUniformPostInterpolant` under intuitionistic provable
bi-implication on the source formula. -/
theorem IsIntUniformPostInterpolant.congr_biimp
    (hbi : IntProvable (∅ : Set (IntFormula P)) (φ₁.biimp φ₂)) :
    φ₁.IsIntUniformPostInterpolant S ψ ↔ φ₂.IsIntUniformPostInterpolant S ψ :=
  ⟨of_biimp hbi, of_biimp (.and_intro hbi.and_elim_right hbi.and_elim_left)⟩

/-- Every formula whose variables already lie in `S` is its own intuitionistic uniform
post-interpolant over `S`. -/
theorem IsIntUniformPostInterpolant.of_varSet_subset (hsub : φ.varSet ⊆ S) :
    φ.IsIntUniformPostInterpolant S φ :=
  ⟨hsub, IntProvable.imp_refl φ, fun _ _ h ↦ h⟩

/-- `ψ` is a classical uniform post-interpolant of `φ` over the allowed atom set `S`:
its variables lie in `S`, `∅ ⊢_CPC φ → ψ`, and every `S`-formula `χ` classically implied by `φ`
is already classically implied by `ψ`. -/
def IsClassicUniformPostInterpolant (S : Set P) (φ ψ : IntFormula P) : Prop :=
  ψ.varSet ⊆ S ∧ ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ∧
    ∀ χ : IntFormula P, χ.varSet ⊆ S →
      ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
      ClassicIntProvable (∅ : Set (IntFormula P)) (ψ.imp χ)

/-- Definitional unfolding of `IntFormula.IsClassicUniformPostInterpolant`. -/
lemma isClassicUniformPostInterpolant_def (S : Set P) (φ ψ : IntFormula P) :
    IsClassicUniformPostInterpolant S φ ψ =
      (ψ.varSet ⊆ S ∧ ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ∧
        ∀ χ : IntFormula P, χ.varSet ⊆ S →
          ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
          ClassicIntProvable (∅ : Set (IntFormula P)) (ψ.imp χ)) := rfl

/-- Characterization of `IntFormula.IsClassicUniformPostInterpolant`. -/
lemma isClassicUniformPostInterpolant_iff :
    φ.IsClassicUniformPostInterpolant S ψ ↔
      ψ.varSet ⊆ S ∧ ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ∧
        ∀ χ : IntFormula P, χ.varSet ⊆ S →
          ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
          ClassicIntProvable (∅ : Set (IntFormula P)) (ψ.imp χ) := Iff.rfl

/-- Uniqueness up to classical provable bi-implication of uniform post-interpolants. -/
theorem IsClassicUniformPostInterpolant.biimp (h₁ : φ.IsClassicUniformPostInterpolant S ψ₁)
    (h₂ : φ.IsClassicUniformPostInterpolant S ψ₂) :
    ClassicIntProvable (∅ : Set (IntFormula P)) (ψ₁.biimp ψ₂) :=
  IntProvable.and_intro (h₁.2.2 ψ₂ h₂.1 h₂.2.1) (h₂.2.2 ψ₁ h₁.1 h₁.2.1)

/-- Transitivity of classical uniform post-interpolation along decreasing atom sets `S₂ ⊆ S₁`. -/
theorem IsClassicUniformPostInterpolant.trans (hS : S₂ ⊆ S₁)
    (h₁ : φ.IsClassicUniformPostInterpolant S₁ ψ₁)
    (h₂ : ψ₁.IsClassicUniformPostInterpolant S₂ ψ₂) :
    φ.IsClassicUniformPostInterpolant S₂ ψ₂ :=
  ⟨h₂.1, IntProvable.imp_trans h₁.2.1 h₂.2.1,
    fun χ hχ hφχ ↦ h₂.2.2 χ hχ (h₁.2.2 χ (hχ.trans hS) hφχ)⟩

/-- Classical uniform post-interpolants are preserved under classical provable bi-implication on
the source formula. -/
theorem IsClassicUniformPostInterpolant.of_biimp
    (hbi : ClassicIntProvable (∅ : Set (IntFormula P)) (φ₁.biimp φ₂))
    (h : φ₁.IsClassicUniformPostInterpolant S ψ) : φ₂.IsClassicUniformPostInterpolant S ψ :=
  ⟨h.1, IntProvable.imp_trans (IntProvable.and_elim_right hbi) h.2.1,
    fun χ hχ hφ₂χ ↦ h.2.2 χ hχ (IntProvable.imp_trans (IntProvable.and_elim_left hbi) hφ₂χ)⟩

/-- Congruence of `IntFormula.IsClassicUniformPostInterpolant` under classical provable
bi-implication on the source formula. -/
theorem IsClassicUniformPostInterpolant.congr_biimp
    (hbi : ClassicIntProvable (∅ : Set (IntFormula P)) (φ₁.biimp φ₂)) :
    φ₁.IsClassicUniformPostInterpolant S ψ ↔ φ₂.IsClassicUniformPostInterpolant S ψ :=
  ⟨of_biimp hbi, of_biimp (IntProvable.and_intro
    (IntProvable.and_elim_right hbi) (IntProvable.and_elim_left hbi))⟩

/-- Every formula whose variables already lie in `S` is its own classical uniform post-interpolant
over `S`. -/
theorem IsClassicUniformPostInterpolant.of_varSet_subset (hsub : φ.varSet ⊆ S) :
    φ.IsClassicUniformPostInterpolant S φ :=
  ⟨hsub, IntProvable.imp_refl φ, fun _ _ h ↦ h⟩

end UniformPostInterpolantAPI
end IntFormula

end

/-! ### Classical Uniform Post-Interpolation -/

namespace IntFormula
section ClassicalUniformInterpolation
variable {P : Type u}

private lemma varSet_bind_subset {Q : Type*} (σ : P → IntFormula Q) (φ : IntFormula P)
    {T : Set Q} (hσ : ∀ p ∈ φ.varSet, (σ p).varSet ⊆ T) : (φ.bind σ).varSet ⊆ T := by
  induction φ with
  | var p => exact hσ p (Set.mem_singleton p)
  | bot => exact Set.empty_subset T
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    exact Set.union_subset (ih₁ fun p hp ↦ hσ p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ hσ p (Set.mem_union_right _ hp))

private lemma bind_eq_self_of_eq_var {σ : P → IntFormula P} {φ : IntFormula P}
    (hσ : ∀ p ∈ φ.varSet, σ p = .var p) : φ.bind σ = φ := by
  induction φ with
  | var p => exact hσ p (Set.mem_singleton p)
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁ fun p hp ↦ hσ p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ hσ p (Set.mem_union_right _ hp)]

private noncomputable def elimVarClassic (q : P) (φ : IntFormula P) : IntFormula P := by
  classical
  exact (φ.bind fun p ↦ if p = q then .top else .var p).or
    (φ.bind fun p ↦ if p = q then .bot else .var p)

private lemma elimVarClassic_spec (q : P) (φ : IntFormula P) :
    (elimVarClassic q φ).varSet ⊆ φ.varSet \ {q} ∧
      ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp (elimVarClassic q φ)) ∧
      ∀ χ : IntFormula P, q ∉ χ.varSet →
        ClassicIntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
        ClassicIntProvable (∅ : Set (IntFormula P)) ((elimVarClassic q φ).imp χ) := by
  classical
  let σ : Bool → P → IntFormula P :=
    fun b p ↦ if p = q then (if b then .top else .bot) else .var p
  have hdef : elimVarClassic q φ = (φ.bind (σ true)).or (φ.bind (σ false)) := rfl
  have hsub : ∀ b, (φ.bind (σ b)).varSet ⊆ φ.varSet \ {q} := fun b ↦
    varSet_bind_subset (σ b) φ fun p hp ↦ by by_cases hpq : p = q <;> cases b <;> simp [σ, hpq, hp]
  have heval : ∀ (b : Bool) (v : P → Bool),
      (φ.bind (σ b)).eval v = φ.eval (fun p ↦ if p = q then b else v p) := fun b v ↦ by
    rw [IntFormula.eval_bind]
    exact IntFormula.eval_congr fun p _ ↦ by by_cases hpq : p = q <;> cases b <;> simp [σ, hpq]
  refine ⟨by rw [hdef]; exact Set.union_subset (hsub true) (hsub false), ?_, fun χ hqχ hφχ ↦ ?_⟩
  · rw [← heytingValid_bool_iff_classicIntProvable, heytingValid_iff]
    intro v
    rw [hdef, IntFormula.eval_imp, IntFormula.eval_or, heval, heval, himp_eq_top_iff]
    have hcongr : φ.eval v = φ.eval (fun p ↦ if p = q then v q else v p) :=
      IntFormula.eval_congr fun p _ ↦ by by_cases hpq : p = q <;> simp [hpq]
    rw [hcongr]; cases v q <;> [exact le_sup_right; exact le_sup_left]
  · rw [← heytingValid_bool_iff_classicIntProvable, heytingValid_iff] at hφχ ⊢
    intro v
    rw [hdef, IntFormula.eval_imp, IntFormula.eval_or, heval, heval, himp_eq_top_iff]
    have hstep : ∀ b : Bool, φ.eval (fun p ↦ if p = q then b else v p) ≤ χ.eval v := fun b ↦ by
      have h1 := hφχ (fun p ↦ if p = q then b else v p)
      rw [IntFormula.eval_imp, himp_eq_top_iff] at h1
      have hχ : χ.eval (fun p ↦ if p = q then b else v p) = χ.eval v :=
        IntFormula.eval_congr fun p hp ↦ by simp [show p ≠ q from fun e ↦ hqχ (e ▸ hp)]
      rwa [hχ] at h1
    exact sup_le (hstep true) (hstep false)

private lemma lift_single_var_elim {R : IntFormula P → IntFormula P → Prop}
    (hrefl : ∀ φ, R φ φ) (htrans : ∀ {φ ψ χ}, R φ ψ → R ψ χ → R φ χ)
    (helim : ∀ (q : P) (φ : IntFormula P), ∃ ψ : IntFormula P,
      ψ.varSet ⊆ φ.varSet \ {q} ∧ R φ ψ ∧ ∀ χ, q ∉ χ.varSet → R φ χ → R ψ χ)
    (S : Set P) (φ : IntFormula P) :
    ∃ ψ : IntFormula P, ψ.varSet ⊆ S ∧ R φ ψ ∧ ∀ χ, χ.varSet ⊆ S → R φ χ → R ψ χ := by
  classical
  have haux : ∀ (l : List P) (θ : IntFormula P), (∀ p ∈ θ.varSet, p ∈ S ∨ p ∈ l) →
      ∃ ψ : IntFormula P, ψ.varSet ⊆ S ∧ R θ ψ ∧ ∀ χ, χ.varSet ⊆ S → R θ χ → R ψ χ := by
    intro l
    induction l with
    | nil => exact fun θ hθ ↦ ⟨θ, fun p hp ↦ by simpa using hθ p hp, hrefl θ, fun _ _ h ↦ h⟩
    | cons q l ih =>
      intro θ hθ
      by_cases hqS : q ∈ S
      · exact ih θ fun p hp ↦ (hθ p hp).elim Or.inl fun h ↦
          (List.mem_cons.mp h).elim (fun e ↦ Or.inl (e ▸ hqS)) Or.inr
      · obtain ⟨ψ₁, hvar₁, himp₁, huniv₁⟩ := helim q θ
        obtain ⟨ψ, hψvar, hψimp, hψuniv⟩ := ih ψ₁ fun p hp ↦
          let ⟨hpθ, hpq⟩ := hvar₁ hp
          (hθ p hpθ).elim Or.inl fun h ↦
            (List.mem_cons.mp h).elim (fun e ↦ (hpq e).elim) Or.inr
        exact ⟨ψ, hψvar, htrans himp₁ hψimp,
          fun χ hχ hθχ ↦ hψuniv χ hχ (huniv₁ χ (fun hqχ ↦ hqS (hχ hqχ)) hθχ)⟩
  exact haux φ.varList φ fun p hp ↦ Or.inr (IntFormula.mem_varList_iff.mpr hp)

end ClassicalUniformInterpolation
end IntFormula

@[expose] public section

namespace ClassicIntProvable

/-- **Classical Uniform Post-Interpolation**: for every set of allowed propositional variables
`S : Set P` and every formula `φ : IntFormula P`, there exists a classical uniform
post-interpolant `ψ` of `φ` over `S`. -/
theorem exists_uniformPostInterpolant {P : Type u} (S : Set P) (φ : IntFormula P) :
    ∃ ψ : IntFormula P, φ.IsClassicUniformPostInterpolant S ψ :=
  IntFormula.lift_single_var_elim
    (R := fun a b ↦ ClassicIntProvable (∅ : Set (IntFormula P)) (a.imp b))
    IntProvable.imp_refl IntProvable.imp_trans
    (fun q θ ↦ ⟨IntFormula.elimVarClassic q θ, IntFormula.elimVarClassic_spec q θ⟩) S φ

end ClassicIntProvable

namespace IntFormula

/-- Chosen classical uniform post-interpolant of `φ` over the allowed atom set `S`. -/
noncomputable def classicUniformPostInterpolant {P : Type u} (S : Set P) (φ : IntFormula P) :
    IntFormula P :=
  Classical.choose (ClassicIntProvable.exists_uniformPostInterpolant S φ)

/-- Specification of `IntFormula.classicUniformPostInterpolant`: it satisfies
`IntFormula.IsClassicUniformPostInterpolant S φ`. -/
theorem classicUniformPostInterpolant_spec {P : Type u} (S : Set P) (φ : IntFormula P) :
    φ.IsClassicUniformPostInterpolant S (φ.classicUniformPostInterpolant S) :=
  Classical.choose_spec (ClassicIntProvable.exists_uniformPostInterpolant S φ)

/-! ### Pitts's Mutually Recursive Existential and Universal Approximations -/

section PittsConstruction
variable {P : Type u} [DecidableEq P]

private noncomputable def pittsEClause (q : P) (Γ : Multiset (IntFormula P))
    (rec : ∀ y, G4OptionLT y (Γ, none) → IntFormula P) :
    {φ : IntFormula P // φ ∈ Γ.toList} → IntFormula P
  | ⟨var p, _⟩ => if p = q then top else var p
  | ⟨imp (var p) D, hφ⟩ =>
    if p = q then top
    else (var p).imp (rec (D ::ₘ Γ.erase ((var p).imp D), none)
      (g4OptionLT_ctx_impVar none (Multiset.mem_toList.mp hφ)))
  | ⟨imp (imp X Y) D, hφ⟩ =>
    let hmem : ((X.imp Y).imp D) ∈ Γ := Multiset.mem_toList.mp hφ
    (rec (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y)
      (g4OptionLT_impLImp_left none hmem)).imp
      (rec (D ::ₘ Γ.erase ((X.imp Y).imp D), none) (g4OptionLT_impLImp_right none hmem))
  | _ => top

private noncomputable def pittsALeftClause (q : P) (Γ : Multiset (IntFormula P))
    (C : IntFormula P) (rec : ∀ y, G4OptionLT y (Γ, some C) → IntFormula P) :
    {φ : IntFormula P // φ ∈ Γ.toList} → IntFormula P
  | ⟨imp (var p) D, hφ⟩ =>
    if p = q then bot
    else (var p).and (rec (D ::ₘ Γ.erase ((var p).imp D), some C)
      (g4OptionLT_ctx_impVar (some C) (Multiset.mem_toList.mp hφ)))
  | ⟨imp (imp X Y) D, hφ⟩ =>
    let hmem : ((X.imp Y).imp D) ∈ Γ := Multiset.mem_toList.mp hφ
    (rec (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y)
      (g4OptionLT_impLImp_left (some C) hmem)).and
      (rec (D ::ₘ Γ.erase ((X.imp Y).imp D), some C) (g4OptionLT_impLImp_right (some C) hmem))
  | _ => bot

private noncomputable def pittsARightClause (q : P) (Γ : Multiset (IntFormula P)) :
    (C : IntFormula P) → (∀ y, G4OptionLT y (Γ, some C) → IntFormula P) → IntFormula P
  | var r, _ => if var r ∈ Γ then top else if r = q then bot else var r
  | or C₁ C₂, rec =>
    (rec (Γ, some C₁) (g4OptionLT_or_left Γ C₁ C₂)).or
      (rec (Γ, some C₂) (g4OptionLT_or_right Γ C₁ C₂))
  | _, _ => bot

private noncomputable def pittsStep (q : P)
    (x : Multiset (IntFormula P) × Option (IntFormula P))
    (rec : ∀ y, G4OptionLT y x → IntFormula P) : IntFormula P :=
  match x, rec with
  | (Γ, o), rec =>
    match classifyG4Context Γ with
    | some (.bot _) => match o with | none => bot | some _ => top
    | some (.and A B hab) => rec (A ::ₘ B ::ₘ Γ.erase (A.and B), o) (g4OptionLT_ctx_and o hab)
    | some (.or A B hab) =>
      let fA := rec (A ::ₘ Γ.erase (A.or B), o) (g4OptionLT_ctx_or_left o hab)
      let fB := rec (B ::ₘ Γ.erase (A.or B), o) (g4OptionLT_ctx_or_right o hab)
      match o with | none => fA.or fB | some _ => fA.and fB
    | some (.impBot D hd) => rec (Γ.erase (bot.imp D), o) (g4OptionLT_ctx_impBot o hd)
    | some (.impVar p D _ hi) => rec (D ::ₘ Γ.erase ((var p).imp D), o) (g4OptionLT_ctx_impVar o hi)
    | some (.impAnd A B D hd) =>
      rec ((A.imp (B.imp D)) ::ₘ Γ.erase ((A.and B).imp D), o) (g4OptionLT_ctx_impAnd o hd)
    | some (.impOr A B D hd) =>
      rec ((A.imp D) ::ₘ (B.imp D) ::ₘ Γ.erase ((A.or B).imp D), o) (g4OptionLT_ctx_impOr o hd)
    | none =>
      match o, rec with
      | none, rec => conjList (Γ.toList.attach.map (pittsEClause q Γ rec))
      | some (and C₁ C₂), rec =>
        (rec (Γ, some C₁) (g4OptionLT_and_left Γ C₁ C₂)).and
          (rec (Γ, some C₂) (g4OptionLT_and_right Γ C₁ C₂))
      | some (imp C₁ C₂), rec => rec (C₁ ::ₘ Γ, some C₂) (g4OptionLT_impR Γ C₁ C₂)
      | some C, rec =>
        (rec (Γ, none) (g4OptionLT_none_some Γ C)).imp
          ((pittsARightClause q Γ C rec).or
            (disjList (Γ.toList.attach.map (pittsALeftClause q Γ C rec))))

private noncomputable def pittsAux (q : P) :
    Multiset (IntFormula P) × Option (IntFormula P) → IntFormula P :=
  WellFounded.fix g4OptionLT_wf (pittsStep q)

private lemma pittsAux_eq (q : P) (x : Multiset (IntFormula P) × Option (IntFormula P)) :
    pittsAux q x = pittsStep q x (fun y _ ↦ pittsAux q y) :=
  WellFounded.fix_eq g4OptionLT_wf (pittsStep q) x

private def pittsVarSet : Multiset (IntFormula P) × Option (IntFormula P) → Set P
  | (Γ, none) => {p | ∃ φ ∈ Γ, p ∈ φ.varSet}
  | (Γ, some C) => C.varSet ∪ {p | ∃ φ ∈ Γ, p ∈ φ.varSet}

private lemma pittsVarSet_replace_subset {Γ Y : Multiset (IntFormula P)}
    {φ : IntFormula P} (o : Option (IntFormula P)) (hφ : φ ∈ Γ)
    (hY : ∀ y ∈ Y, y.varSet ⊆ φ.varSet) :
    pittsVarSet (Y + Γ.erase φ, o) ⊆ pittsVarSet (Γ, o) := by
  have hctx : {p | ∃ θ ∈ Y + Γ.erase φ, p ∈ θ.varSet} ⊆ {p | ∃ θ ∈ Γ, p ∈ θ.varSet} := by
    rintro p ⟨θ, hθ, hp⟩
    rcases Multiset.mem_add.mp hθ with hθY | hθE
    · exact ⟨φ, hφ, hY θ hθY hp⟩
    · exact ⟨θ, Multiset.mem_of_mem_erase hθE, hp⟩
  cases o with
  | none => exact hctx
  | some C => exact Set.union_subset_union_right C.varSet hctx

private lemma pittsVarSet_impLImp_left_subset {Γ : Multiset (IntFormula P)}
    {X Y D : IntFormula P} (o : Option (IntFormula P)) (hmem : ((X.imp Y).imp D) ∈ Γ) :
    pittsVarSet (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y) ⊆ pittsVarSet (Γ, o) := by
  have hctx : pittsVarSet (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y) ⊆
      pittsVarSet (Γ, none) := by
    rintro r (hrY | ⟨ψ, hψ, hrψ⟩)
    · exact ⟨(X.imp Y).imp D, hmem, Or.inl (Or.inr hrY)⟩
    · simp only [Multiset.mem_cons] at hψ
      rcases hψ with hX | hYD | hE
      · rw [hX] at hrψ; exact ⟨(X.imp Y).imp D, hmem, Or.inl (Or.inl hrψ)⟩
      · rw [hYD] at hrψ
        rcases hrψ with hrY | hrD
        · exact ⟨(X.imp Y).imp D, hmem, Or.inl (Or.inr hrY)⟩
        · exact ⟨(X.imp Y).imp D, hmem, Or.inr hrD⟩
      · exact ⟨ψ, Multiset.mem_of_mem_erase hE, hrψ⟩
  cases o with
  | none => exact hctx
  | some C => exact hctx.trans Set.subset_union_right

private lemma pittsVarSet_replace_one {Γ : Multiset (IntFormula P)} {φ ψ : IntFormula P}
    (o : Option (IntFormula P)) (hφ : φ ∈ Γ) (hψ : ψ.varSet ⊆ φ.varSet) :
    pittsVarSet (ψ ::ₘ Γ.erase φ, o) ⊆ pittsVarSet (Γ, o) := by
  simpa using pittsVarSet_replace_subset o hφ (Y := {ψ}) fun y hy ↦ by
    rcases Multiset.mem_singleton.mp hy with rfl; exact hψ

private lemma pittsVarSet_replace_two {Γ : Multiset (IntFormula P)} {φ ψ₁ ψ₂ : IntFormula P}
    (o : Option (IntFormula P)) (hφ : φ ∈ Γ)
    (h₁ : ψ₁.varSet ⊆ φ.varSet) (h₂ : ψ₂.varSet ⊆ φ.varSet) :
    pittsVarSet (ψ₁ ::ₘ ψ₂ ::ₘ Γ.erase φ, o) ⊆ pittsVarSet (Γ, o) := by
  simpa [Multiset.insert_eq_cons] using pittsVarSet_replace_subset o hφ (Y := {ψ₁, ψ₂})
    fun y hy ↦ by
      have hy' : y = ψ₁ ∨ y = ψ₂ := by simpa using hy
      rcases hy' with rfl | rfl <;> assumption

private lemma pittsAux_varSet (q : P)
    (s : Multiset (IntFormula P) × Option (IntFormula P)) :
    (pittsAux q s).varSet ⊆ pittsVarSet s \ {q} := by
  refine g4OptionLT_wf.induction
    (C := fun x ↦ (pittsAux q x).varSet ⊆ pittsVarSet x \ {q}) s ?_
  rintro ⟨Γ, o⟩ ih
  rw [pittsAux_eq]; dsimp only [pittsStep]
  cases hcls : classifyG4Context Γ with
  | some r =>
    cases r with
    | bot _ => cases o <;> simp
    | and A B hab =>
      exact (ih _ (g4OptionLT_ctx_and o hab)).trans (Set.sdiff_subset_sdiff_left <|
        pittsVarSet_replace_two o hab Set.subset_union_left Set.subset_union_right)
    | or A B hab =>
      have hA := (ih _ (g4OptionLT_ctx_or_left o hab)).trans (Set.sdiff_subset_sdiff_left <|
        pittsVarSet_replace_one o hab Set.subset_union_left)
      have hB := (ih _ (g4OptionLT_ctx_or_right o hab)).trans (Set.sdiff_subset_sdiff_left <|
        pittsVarSet_replace_one o hab Set.subset_union_right)
      cases o <;> exact Set.union_subset hA hB
    | impBot D hd =>
      refine (ih _ (g4OptionLT_ctx_impBot o hd)).trans (Set.sdiff_subset_sdiff_left ?_)
      simpa using pittsVarSet_replace_subset o hd (Y := 0) fun _ h ↦ (Multiset.notMem_zero _ h).elim
    | impVar p D _ hi =>
      exact (ih _ (g4OptionLT_ctx_impVar o hi)).trans (Set.sdiff_subset_sdiff_left <|
        pittsVarSet_replace_one o hi Set.subset_union_right)
    | impAnd A B D hd =>
      exact (ih _ (g4OptionLT_ctx_impAnd o hd)).trans (Set.sdiff_subset_sdiff_left <|
        pittsVarSet_replace_one o hd (by
          simp only [varSet_imp, varSet_and, Set.union_assoc]; exact Set.Subset.rfl))
    | impOr A B D hd =>
      exact (ih _ (g4OptionLT_ctx_impOr o hd)).trans (Set.sdiff_subset_sdiff_left <|
        pittsVarSet_replace_two o hd (Set.union_subset_union_left _ Set.subset_union_left)
          (Set.union_subset_union_left _ Set.subset_union_right))
  | none =>
    cases o with
    | none =>
      refine varSet_conjList_subset fun θ hθ ↦ ?_
      rcases List.mem_map.mp hθ with ⟨⟨φ, hφ⟩, _, rfl⟩
      have hmem : φ ∈ Γ := Multiset.mem_toList.mp hφ
      cases φ with
      | var a =>
        dsimp only [pittsEClause]
        split_ifs with haq
        · simp
        · exact Set.singleton_subset_iff.mpr ⟨⟨var a, hmem, Set.mem_singleton a⟩, haq⟩
      | bot | and _ _ | or _ _ => simp [pittsEClause]
      | imp X D =>
        cases X with
        | var p =>
          dsimp only [pittsEClause]
          split_ifs with hpq
          · simp
          · exact Set.union_subset
              (Set.singleton_subset_iff.mpr ⟨⟨(var p).imp D, hmem, Or.inl rfl⟩, hpq⟩)
              ((ih _ (g4OptionLT_ctx_impVar none hmem)).trans (Set.sdiff_subset_sdiff_left <|
                pittsVarSet_replace_one none hmem Set.subset_union_right))
        | bot | and _ _ | or _ _ => simp [pittsEClause]
        | imp X Y =>
          dsimp only [pittsEClause]
          exact Set.union_subset
            ((ih _ (g4OptionLT_impLImp_left none hmem)).trans
              (Set.sdiff_subset_sdiff_left (pittsVarSet_impLImp_left_subset none hmem)))
            ((ih _ (g4OptionLT_impLImp_right none hmem)).trans (Set.sdiff_subset_sdiff_left <|
              pittsVarSet_replace_one none hmem Set.subset_union_right))
    | some C =>
      have hleft : (disjList (Γ.toList.attach.map
          (pittsALeftClause q Γ C (fun y _ ↦ pittsAux q y)))).varSet ⊆
            pittsVarSet (Γ, some C) \ {q} :=
        varSet_disjList_subset fun θ hθ ↦ by
          rcases List.mem_map.mp hθ with ⟨⟨φ, hφ⟩, _, rfl⟩
          have hmem : φ ∈ Γ := Multiset.mem_toList.mp hφ
          cases φ with
          | var _ | bot | and _ _ | or _ _ => simp [pittsALeftClause]
          | imp X D =>
            cases X with
            | var p =>
              dsimp only [pittsALeftClause]
              split_ifs with hpq
              · simp
              · exact Set.union_subset
                  (Set.singleton_subset_iff.mpr ⟨Or.inr ⟨(var p).imp D, hmem, Or.inl rfl⟩, hpq⟩)
                  ((ih _ (g4OptionLT_ctx_impVar (some C) hmem)).trans
                    (Set.sdiff_subset_sdiff_left <|
                      pittsVarSet_replace_one (some C) hmem Set.subset_union_right))
            | bot | and _ _ | or _ _ => simp [pittsALeftClause]
            | imp X Y =>
              dsimp only [pittsALeftClause]
              exact Set.union_subset
                ((ih _ (g4OptionLT_impLImp_left (some C) hmem)).trans
                  (Set.sdiff_subset_sdiff_left (pittsVarSet_impLImp_left_subset (some C) hmem)))
                ((ih _ (g4OptionLT_impLImp_right (some C) hmem)).trans
                  (Set.sdiff_subset_sdiff_left <|
                    pittsVarSet_replace_one (some C) hmem Set.subset_union_right))
      cases C with
      | and C₁ C₂ =>
        exact Set.union_subset
          ((ih _ (g4OptionLT_and_left Γ C₁ C₂)).trans (Set.sdiff_subset_sdiff_left <|
            Set.union_subset_union_left _ Set.subset_union_left))
          ((ih _ (g4OptionLT_and_right Γ C₁ C₂)).trans (Set.sdiff_subset_sdiff_left <|
            Set.union_subset_union_left _ Set.subset_union_right))
      | imp C₁ C₂ =>
        refine (ih _ (g4OptionLT_impR Γ C₁ C₂)).trans (Set.sdiff_subset_sdiff_left ?_)
        rintro r (hr₂ | ⟨θ, hθ, hrθ⟩)
        · exact Or.inl (Or.inr hr₂)
        · exact (Multiset.mem_cons.mp hθ).elim (fun e ↦ Or.inl (Or.inl (e ▸ hrθ)))
            fun hΓ ↦ Or.inr ⟨θ, hΓ, hrθ⟩
      | var r =>
        refine Set.union_subset
          ((ih _ (g4OptionLT_none_some Γ (var r))).trans
            (Set.sdiff_subset_sdiff_left Set.subset_union_right))
          (Set.union_subset ?_ hleft)
        dsimp only [pittsARightClause]
        split_ifs with hrΓ hrq
        · simp
        · simp
        · exact Set.singleton_subset_iff.mpr ⟨Or.inl rfl, hrq⟩
      | bot =>
        exact Set.union_subset
          ((ih _ (g4OptionLT_none_some Γ bot)).trans
            (Set.sdiff_subset_sdiff_left Set.subset_union_right))
          (Set.union_subset (by simp [pittsARightClause]) hleft)
      | or C₁ C₂ =>
        exact Set.union_subset
          ((ih _ (g4OptionLT_none_some Γ (C₁.or C₂))).trans
            (Set.sdiff_subset_sdiff_left Set.subset_union_right))
          (Set.union_subset (Set.union_subset
            ((ih _ (g4OptionLT_or_left Γ C₁ C₂)).trans (Set.sdiff_subset_sdiff_left <|
              Set.union_subset_union_left _ Set.subset_union_left))
            ((ih _ (g4OptionLT_or_right Γ C₁ C₂)).trans (Set.sdiff_subset_sdiff_left <|
              Set.union_subset_union_left _ Set.subset_union_right))) hleft)

private abbrev PittsSoundProp (q : P)
    (x : Multiset (IntFormula P) × Option (IntFormula P)) : Prop :=
  match x.2 with
  | none => IntProvable (multisetTheory x.1) (pittsAux q x)
  | some C => IntProvable (multisetTheory x.1) ((pittsAux q x).imp C)

private lemma provable_of_cons_erase {Γ : Multiset (IntFormula P)} {φ D ψ : IntFormula P}
    {Δ : Set (IntFormula P)} (hΓ : multisetTheory Γ ⊆ Δ) (hD : IntProvable Δ D)
    (h : IntProvable (multisetTheory (D ::ₘ Γ.erase φ)) ψ) : IntProvable Δ ψ :=
  h.of_forall_provable fun _ hθ ↦
    (Multiset.mem_cons.mp hθ).elim (fun e ↦ e ▸ hD) fun hE ↦
      .hyp (hΓ (Multiset.mem_of_mem_erase hE))

private lemma pittsAux_sound_irr_some (q : P) {Γ : Multiset (IntFormula P)}
    (hcls : classifyG4Context Γ = none) {C : IntFormula P}
    (hE : IntProvable (multisetTheory Γ) (pittsAux q (Γ, none)))
    (ihC : ∀ y, G4OptionLT y (Γ, some C) → PittsSoundProp q y) :
    PittsSoundProp q (Γ, some C) := by
  have hleft_sound : IntProvable (multisetTheory Γ)
      ((disjList (Γ.toList.attach.map
        (pittsALeftClause q Γ C (fun y _ ↦ pittsAux q y)))).imp C) :=
    intProvable_disjList_imp fun θ hθ ↦ by
      rcases List.mem_map.mp hθ with ⟨⟨φ, hφ⟩, _, rfl⟩
      have hmem : φ ∈ Γ := Multiset.mem_toList.mp hφ
      cases φ with
      | var _ | bot | and _ _ | or _ _ => exact .axEFQ _
      | imp X D =>
        cases X with
        | var p =>
          dsimp only [pittsALeftClause]
          split_ifs
          · exact .axEFQ _
          · rw [← IntProvable.insert_iff]
            let A_f := pittsAux q (D ::ₘ Γ.erase ((var p).imp D), some C)
            have hD : IntProvable (insert ((var p).and A_f) (multisetTheory Γ)) D :=
              .mp (.hyp (Set.mem_insert_of_mem _ hmem))
                (IntProvable.and_elim_left (.hyp (Set.mem_insert _ _)))
            exact .mp (provable_of_cons_erase (Set.subset_insert _ _) hD
                (ihC _ (g4OptionLT_ctx_impVar (some C) hmem)))
              (IntProvable.and_elim_right (.hyp (Set.mem_insert _ _)))
        | bot | and _ _ | or _ _ => exact .axEFQ _
        | imp X Y =>
          dsimp only [pittsALeftClause]; rw [← IntProvable.insert_iff]
          let L_f := pittsAux q (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y)
          let R_f := pittsAux q (D ::ₘ Γ.erase ((X.imp Y).imp D), some C)
          have hD_imp : IntProvable (multisetTheory Γ) (L_f.imp D) :=
            IntProvable.insert_iff.mp (provable_D_of_multiset_impLImp hmem
              (ihC _ (g4OptionLT_impLImp_left (some C) hmem)))
          have hD : IntProvable (insert (L_f.and R_f) (multisetTheory Γ)) D :=
            .mp (hD_imp.mono (Set.subset_insert _ _))
              (IntProvable.and_elim_left (.hyp (Set.mem_insert _ _)))
          exact .mp (provable_of_cons_erase (Set.subset_insert _ _) hD
              (ihC _ (g4OptionLT_impLImp_right (some C) hmem)))
            (IntProvable.and_elim_right (.hyp (Set.mem_insert _ _)))
  have hright_sound : IntProvable (multisetTheory Γ)
      ((pittsARightClause q Γ C (fun y _ ↦ pittsAux q y)).imp C) := by
    cases C with
    | var r =>
      dsimp only [pittsARightClause]
      split_ifs with hrΓ hrq
      · exact .mp (.axI1 _ _) (.hyp hrΓ)
      · exact .axEFQ _
      · exact IntProvable.imp_refl _
    | bot => exact IntProvable.imp_refl _
    | or C₁ C₂ =>
      dsimp only [pittsARightClause]
      exact IntProvable.or_imp_iff.mpr
        ⟨(ihC _ (g4OptionLT_or_left Γ C₁ C₂)).imp_trans (.axD1 _ _),
         (ihC _ (g4OptionLT_or_right Γ C₁ C₂)).imp_trans (.axD2 _ _)⟩
    | and _ _ | imp _ _ => exact IntProvable.axEFQ _
  have hbody : IntProvable (multisetTheory Γ)
      (((pittsARightClause q Γ C (fun y _ ↦ pittsAux q y)).or
        (disjList (Γ.toList.attach.map
          (pittsALeftClause q Γ C (fun y _ ↦ pittsAux q y))))).imp C) :=
    IntProvable.or_imp_iff.mpr ⟨hright_sound, hleft_sound⟩
  cases C with
  | and C₁ C₂ =>
    dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
    exact IntProvable.imp_and_iff.mpr
      ⟨(IntProvable.axC1 _ _).imp_trans (ihC _ (g4OptionLT_and_left Γ C₁ C₂)),
       (IntProvable.axC2 _ _).imp_trans (ihC _ (g4OptionLT_and_right Γ C₁ C₂))⟩
  | imp C₁ C₂ =>
    have h1 : IntProvable (multisetTheory (C₁ ::ₘ Γ)) ((pittsAux q (C₁ ::ₘ Γ, some C₂)).imp C₂) :=
      ihC (C₁ ::ₘ Γ, some C₂) (g4OptionLT_impR Γ C₁ C₂)
    rw [multisetTheory_cons, IntProvable.insert_iff] at h1
    dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
    rw [← IntProvable.insert_iff, ← IntProvable.insert_iff]
    exact .mp (.mp (h1.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      (.hyp (Set.mem_insert _ _))) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  | var _ | bot | or _ _ =>
    dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
    rw [← IntProvable.insert_iff]
    exact .mp (hbody.mono (Set.subset_insert _ _))
      (.mp (.hyp (Set.mem_insert _ _)) (hE.mono (Set.subset_insert _ _)))

private lemma pittsAux_sound (q : P)
    (s : Multiset (IntFormula P) × Option (IntFormula P)) : PittsSoundProp q s := by
  refine g4OptionLT_wf.induction (C := PittsSoundProp q) s ?_
  rintro ⟨Γ, o⟩ ih
  cases hcls : classifyG4Context Γ with
  | some r =>
    cases r with
    | bot hb =>
      cases o <;>
        (dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls])
      · exact .hyp hb
      · exact .mp (.axI1 _ _) (.mp (.axEFQ _) (.hyp hb))
    | and A B hab =>
      cases o <;>
        (dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
         exact provable_of_multiset_andL hab (ih _ (g4OptionLT_ctx_and _ hab)))
    | or A B hab =>
      cases o with
      | none =>
        dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
        exact provable_of_multiset_orL hab
          (.mp (.axD1 _ _) (ih _ (g4OptionLT_ctx_or_left none hab)))
          (.mp (.axD2 _ _) (ih _ (g4OptionLT_ctx_or_right none hab)))
      | some C =>
        dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
        exact provable_of_multiset_orL hab
          ((IntProvable.axC1 _ _).imp_trans (ih _ (g4OptionLT_ctx_or_left (some C) hab)))
          ((IntProvable.axC2 _ _).imp_trans (ih _ (g4OptionLT_ctx_or_right (some C) hab)))
    | impBot D hd =>
      have hsub : multisetTheory (Γ.erase (bot.imp D)) ⊆ multisetTheory Γ :=
        fun _ h ↦ Multiset.mem_of_mem_erase h
      cases o <;>
        (dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
         exact (ih _ (g4OptionLT_ctx_impBot _ hd)).mono hsub)
    | impVar p D hp hi =>
      cases o <;>
        (dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
         exact provable_of_cons_erase Set.Subset.rfl (.mp (.hyp hi) (.hyp hp))
           (ih _ (g4OptionLT_ctx_impVar _ hi)))
    | impAnd A B D hd =>
      cases o <;>
        (dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
         exact provable_of_multiset_impLAnd hd (ih _ (g4OptionLT_ctx_impAnd _ hd)))
    | impOr A B D hd =>
      cases o <;>
        (dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
         exact provable_of_multiset_impLOr hd (ih _ (g4OptionLT_ctx_impOr _ hd)))
  | none =>
    cases o with
    | none =>
      dsimp only [PittsSoundProp]; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
      refine intProvable_conjList fun θ hθ ↦ ?_
      rcases List.mem_map.mp hθ with ⟨⟨φ, hφ⟩, _, rfl⟩
      have hmem : φ ∈ Γ := Multiset.mem_toList.mp hφ
      cases φ with
      | var p =>
        dsimp only [pittsEClause]
        split_ifs
        · exact IntProvable.top
        · exact .hyp hmem
      | bot | and _ _ | or _ _ => exact IntProvable.top
      | imp X D =>
        cases X with
        | var p =>
          dsimp only [pittsEClause]
          split_ifs
          · exact IntProvable.top
          · rw [← IntProvable.insert_iff]
            exact provable_of_cons_erase (Set.subset_insert _ _)
              (.mp (.hyp (Set.mem_insert_of_mem _ hmem)) (.hyp (Set.mem_insert _ _)))
              (ih _ (g4OptionLT_ctx_impVar none hmem))
        | bot | and _ _ | or _ _ => exact IntProvable.top
        | imp X Y =>
          dsimp only [pittsEClause]; rw [← IntProvable.insert_iff]
          exact provable_of_cons_erase (Set.subset_insert _ _)
            (provable_D_of_multiset_impLImp hmem (ih _ (g4OptionLT_impLImp_left none hmem)))
            (ih _ (g4OptionLT_impLImp_right none hmem))
    | some C => exact pittsAux_sound_irr_some q hcls (ih _ (g4OptionLT_none_some Γ C)) ih

private lemma pittsE_imp_var_of_mem (q : P) {Γ : Multiset (IntFormula P)}
    (hcls : classifyG4Context Γ = none) {p : P} (hp : var p ∈ Γ) (hpq : p ≠ q)
    {Δ : Set (IntFormula P)} : IntProvable Δ ((pittsAux q (Γ, none)).imp (var p)) := by
  rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
  have hmem : var p ∈ Γ.toList.attach.map (pittsEClause q Γ (fun y _ ↦ pittsAux q y)) := by
    refine List.mem_map.mpr ⟨⟨var p, Multiset.mem_toList.mpr hp⟩, List.mem_attach _ _, ?_⟩
    simp [pittsEClause, hpq]
  exact intProvable_conjList_imp_of_mem hmem

private lemma pittsE_imp_impVar_of_mem (q : P) {Γ : Multiset (IntFormula P)}
    (hcls : classifyG4Context Γ = none) {p : P} {D : IntFormula P}
    (hmem : (var p).imp D ∈ Γ) (hpq : p ≠ q) {Δ : Set (IntFormula P)} :
    IntProvable Δ ((pittsAux q (Γ, none)).imp
      ((var p).imp (pittsAux q (D ::ₘ Γ.erase ((var p).imp D), none)))) := by
  rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
  have hm : (var p).imp (pittsAux q (D ::ₘ Γ.erase ((var p).imp D), none)) ∈
      Γ.toList.attach.map (pittsEClause q Γ (fun y _ ↦ pittsAux q y)) := by
    refine List.mem_map.mpr
      ⟨⟨(var p).imp D, Multiset.mem_toList.mpr hmem⟩, List.mem_attach _ _, ?_⟩
    simp [pittsEClause, hpq]
  exact intProvable_conjList_imp_of_mem hm

private lemma pittsE_imp_impImp_of_mem (q : P) {Γ : Multiset (IntFormula P)}
    (hcls : classifyG4Context Γ = none) {X Y D : IntFormula P}
    (hmem : ((X.imp Y).imp D) ∈ Γ) {Δ : Set (IntFormula P)} :
    IntProvable Δ ((pittsAux q (Γ, none)).imp
      ((pittsAux q (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y)).imp
        (pittsAux q (D ::ₘ Γ.erase ((X.imp Y).imp D), none)))) := by
  rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
  have hm : (pittsAux q (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y)).imp
      (pittsAux q (D ::ₘ Γ.erase ((X.imp Y).imp D), none)) ∈
      Γ.toList.attach.map (pittsEClause q Γ (fun y _ ↦ pittsAux q y)) :=
    List.mem_map.mpr
      ⟨⟨(X.imp Y).imp D, Multiset.mem_toList.mpr hmem⟩, List.mem_attach _ _, rfl⟩
  exact intProvable_conjList_imp_of_mem hm

private lemma provable_of_gamma_var_delta_imp (q : P) {Γ Δ : Multiset (IntFormula P)}
    (hcls : classifyG4Context Γ = none) {p : P} {X T : IntFormula P}
    (hpΓ : var p ∈ Γ) (hiΔ : (var p).imp X ∈ Δ) (hpq : p ≠ q)
    (h1 : IntProvable (multisetTheory (X ::ₘ Δ.erase ((var p).imp X)))
      ((pittsAux q (Γ, none)).imp T)) :
    IntProvable (multisetTheory Δ) ((pittsAux q (Γ, none)).imp T) := by
  have hvp : IntProvable (insert (pittsAux q (Γ, none)) (multisetTheory Δ)) (var p) :=
    .mp ((pittsE_imp_var_of_mem q hcls hpΓ hpq).mono (Set.subset_insert _ _))
      (.hyp (Set.mem_insert _ _))
  have hX : IntProvable (insert (pittsAux q (Γ, none)) (multisetTheory Δ)) X :=
    .mp (.hyp (Set.mem_insert_of_mem _ hiΔ)) hvp
  refine imp_of_insert_provable hX (h1.mono fun θ hθ ↦ ?_)
  simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
  rcases hθ with rfl | hE
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Multiset.mem_of_mem_erase hE)

private def PittsUniv (q : P) (x : Multiset (IntFormula P) × Option (IntFormula P)) : Prop :=
  match x.2 with
  | none =>
    ∀ (Δ : Multiset (IntFormula P)) (D : IntFormula P),
      (∀ θ ∈ Δ, q ∉ θ.varSet) → q ∉ D.varSet →
      G4ip (x.1 + Δ) D → IntProvable (multisetTheory Δ) ((pittsAux q x).imp D)
  | some C =>
    ∀ (Δ : Multiset (IntFormula P)),
      (∀ θ ∈ Δ, q ∉ θ.varSet) →
      G4ip (x.1 + Δ) C → IntProvable (multisetTheory Δ) (pittsAux q x)

private lemma forall_notMem_cons_erase {Δ : Multiset (IntFormula P)} {q : P}
    {φ ψ : IntFormula P} (hΔ : ∀ θ ∈ Δ, q ∉ θ.varSet) (hψ : q ∉ ψ.varSet) :
    ∀ θ ∈ ψ ::ₘ Δ.erase φ, q ∉ θ.varSet := fun θ hθ ↦
  (Multiset.mem_cons.mp hθ).elim (fun h ↦ h ▸ hψ) fun hE ↦ hΔ θ (Multiset.mem_of_mem_erase hE)

private lemma forall_notMem_cons₂_erase {Δ : Multiset (IntFormula P)} {q : P}
    {φ ψ₁ ψ₂ : IntFormula P} (hΔ : ∀ θ ∈ Δ, q ∉ θ.varSet)
    (h₁ : q ∉ ψ₁.varSet) (h₂ : q ∉ ψ₂.varSet) :
    ∀ θ ∈ ψ₁ ::ₘ ψ₂ ::ₘ Δ.erase φ, q ∉ θ.varSet := fun θ hθ ↦
  (Multiset.mem_cons.mp hθ).elim (fun h ↦ h ▸ h₁) (forall_notMem_cons_erase hΔ h₂ θ)

private lemma pittsAux_univ_irr_none (q : P) {Γ : Multiset (IntFormula P)}
    (hcls : classifyG4Context Γ = none)
    (ih : ∀ y, G4OptionLT y (Γ, none) → PittsUniv q y) : PittsUniv q (Γ, none) := by
  have hirr : IsG4Irreducible Γ := isG4Irreducible_of_classifyG4Context_eq_none hcls
  have hinner : ∀ {Ω D} (_ : G4ip Ω D), ∀ Δ, Ω = Γ + Δ →
      (∀ θ ∈ Δ, q ∉ θ.varSet) → q ∉ D.varSet →
      IntProvable (multisetTheory Δ) ((pittsAux q (Γ, none)).imp D) := by
    intro Ω D d
    induction d with
    | ax p Ω' =>
      intro Δ hΩ _ hD
      have hpq : p ≠ q := fun heq ↦ hD (heq ▸ Set.mem_singleton p)
      rcases multiset_cons_eq_add_cases hΩ with ⟨hpΓ, _⟩ | ⟨hpΔ, _⟩
      · exact pittsE_imp_var_of_mem q hcls hpΓ hpq
      · exact .mp (.axI1 _ _) (.hyp hpΔ)
    | botL Ω' D =>
      intro Δ hΩ _ _
      rcases multiset_cons_eq_add_cases hΩ with ⟨hbΓ, _⟩ | ⟨hbΔ, _⟩
      · exact (hirr.false (.bot hbΓ)).elim
      · exact .mp (.axI1 _ _) (.mp (.axEFQ D) (.hyp hbΔ))
    | @andL Ω' X Y D _ ihd =>
      intro Δ hΩ hΔ hD
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.and X Y hΓ)).elim
      · have hXY : q ∉ X.varSet ∧ q ∉ Y.varSet := by
          have h := hΔ _ hΔm; simp only [varSet_and, Set.mem_union, not_or] at h; exact h
        exact provable_of_multiset_andL hΔm (ihd (X ::ₘ Y ::ₘ Δ.erase (X.and Y))
          (by rw [hΩ', Multiset.add_cons, Multiset.add_cons])
          (forall_notMem_cons₂_erase hΔ hXY.1 hXY.2) hD)
    | andR _ _ ih₁ ih₂ =>
      intro Δ hΩ hΔ hD
      simp only [varSet_and, Set.mem_union, not_or] at hD
      exact IntProvable.imp_and_iff.mpr ⟨ih₁ Δ hΩ hΔ hD.1, ih₂ Δ hΩ hΔ hD.2⟩
    | @orL Ω' X Y D _ _ ih₁ ih₂ =>
      intro Δ hΩ hΔ hD
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.or X Y hΓ)).elim
      · have hXY : q ∉ X.varSet ∧ q ∉ Y.varSet := by
          have h := hΔ _ hΔm; simp only [varSet_or, Set.mem_union, not_or] at h; exact h
        exact provable_of_multiset_orL hΔm
          (ih₁ (X ::ₘ Δ.erase (X.or Y)) (by rw [hΩ', Multiset.add_cons])
            (forall_notMem_cons_erase hΔ hXY.1) hD)
          (ih₂ (Y ::ₘ Δ.erase (X.or Y)) (by rw [hΩ', Multiset.add_cons])
            (forall_notMem_cons_erase hΔ hXY.2) hD)
    | orR1 _ ih₁ =>
      intro Δ hΩ hΔ hD
      simp only [varSet_or, Set.mem_union, not_or] at hD
      exact (ih₁ Δ hΩ hΔ hD.1).imp_trans (.axD1 _ _)
    | orR2 _ ih₂ =>
      intro Δ hΩ hΔ hD
      simp only [varSet_or, Set.mem_union, not_or] at hD
      exact (ih₂ Δ hΩ hΔ hD.2).imp_trans (.axD2 _ _)
    | @impR Ω' D₁ D₂ _ ih₁ =>
      intro Δ hΩ hΔ hD
      simp only [varSet_imp, Set.mem_union, not_or] at hD
      have h1 := ih₁ (D₁ ::ₘ Δ) (by rw [hΩ, Multiset.add_cons])
        (fun θ hθ ↦ (Multiset.mem_cons.mp hθ).elim (fun e ↦ e ▸ hD.1) (hΔ θ)) hD.2
      rw [multisetTheory_cons, IntProvable.insert_iff] at h1
      rw [← IntProvable.insert_iff, ← IntProvable.insert_iff]
      exact .mp (.mp (h1.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
        (.hyp (Set.mem_insert _ _))) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    | @impLBot Ω' X D _ ihd =>
      intro Δ hΩ hΔ hD
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.impBot X hΓ)).elim
      · exact (ihd (Δ.erase (bot.imp X)) hΩ'
          (fun θ hθ ↦ hΔ θ (Multiset.mem_of_mem_erase hθ)) hD).mono
          fun _ h ↦ Multiset.mem_of_mem_erase h
    | @impLVar Ω' p X D hprem ihd =>
      intro Δ hΩ hΔ hD
      rcases multiset_cons_eq_add_cases hΩ with ⟨hpΓ, hΩ1⟩ | ⟨hpΔ, hΩ1⟩
      · rcases multiset_cons_eq_add_cases hΩ1 with ⟨hiΓ, _⟩ | ⟨hiΔ, hΩ2⟩
        · exact (hirr.false (.impVar p X hpΓ (Multiset.mem_of_mem_erase hiΓ))).elim
        · have hq : p ≠ q ∧ q ∉ X.varSet := by
            have h := hΔ _ hiΔ
            simp only [varSet_imp, varSet_var, Set.mem_union, Set.mem_singleton_iff, not_or] at h
            exact ⟨Ne.symm h.1, h.2⟩
          have heq : var p ::ₘ X ::ₘ Ω' = Γ + (X ::ₘ Δ.erase ((var p).imp X)) := by
            rw [hΩ2, Multiset.cons_swap, ← Multiset.cons_add, Multiset.cons_erase hpΓ,
              Multiset.add_cons]
          exact provable_of_gamma_var_delta_imp q hcls hpΓ hiΔ hq.1
            (ihd (X ::ₘ Δ.erase ((var p).imp X)) heq (forall_notMem_cons_erase hΔ hq.2) hD)
      · rcases multiset_cons_eq_add_cases hΩ1 with ⟨hiΓ, hΩ2⟩ | ⟨hiΔ, hΩ2⟩
        · have hpq : p ≠ q := fun heq ↦ hΔ _ hpΔ (heq ▸ Set.mem_singleton p)
          have heq : var p ::ₘ X ::ₘ Ω' = (X ::ₘ Γ.erase ((var p).imp X)) + Δ := by
            rw [hΩ2, Multiset.cons_swap, ← Multiset.add_cons, Multiset.cons_erase hpΔ,
              Multiset.cons_add]
          have h1 := ih _ (g4OptionLT_ctx_impVar none hiΓ) Δ D hΔ hD (heq ▸ hprem)
          have h2 := pittsE_imp_impVar_of_mem q hcls hiΓ hpq (Δ := multisetTheory Δ)
          rw [← IntProvable.insert_iff]
          exact .mp (h1.mono (Set.subset_insert _ _))
            (.mp (.mp (h2.mono (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))
              (.hyp (Set.mem_insert_of_mem _ hpΔ)))
        · have hiΔ' : (var p).imp X ∈ Δ := Multiset.mem_of_mem_erase hiΔ
          exact provable_of_multiset_impLVar hpΔ hiΔ'
            (ihd (var p ::ₘ X ::ₘ (Δ.erase (var p)).erase ((var p).imp X))
              (by rw [hΩ2, Multiset.add_cons, Multiset.add_cons])
              (forall_notMem_cons₂_erase (fun θ hθ ↦ hΔ θ (Multiset.mem_of_mem_erase hθ))
                (hΔ _ hpΔ) (fun h ↦ hΔ _ hiΔ' (Or.inr h))) hD)
    | @impLAnd Ω' X Y Z D _ ihd =>
      intro Δ hΩ hΔ hD
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.impAnd X Y Z hΓ)).elim
      · have hq : q ∉ (X.imp (Y.imp Z)).varSet := by
          have h := hΔ _ hΔm
          simp only [varSet_imp, varSet_and, Set.union_assoc] at h ⊢; exact h
        exact provable_of_multiset_impLAnd hΔm
          (ihd ((X.imp (Y.imp Z)) ::ₘ Δ.erase ((X.and Y).imp Z))
            (by rw [hΩ', Multiset.add_cons]) (forall_notMem_cons_erase hΔ hq) hD)
    | @impLOr Ω' X Y Z D _ ihd =>
      intro Δ hΩ hΔ hD
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.impOr X Y Z hΓ)).elim
      · have hq : q ∉ (X.imp Z).varSet ∧ q ∉ (Y.imp Z).varSet := by
          have h := hΔ _ hΔm
          simp only [varSet_imp, varSet_or, Set.mem_union, not_or] at h ⊢
          exact ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩
        exact provable_of_multiset_impLOr hΔm
          (ihd ((X.imp Z) ::ₘ (Y.imp Z) ::ₘ Δ.erase ((X.or Y).imp Z))
            (by rw [hΩ', Multiset.add_cons, Multiset.add_cons])
            (forall_notMem_cons₂_erase hΔ hq.1 hq.2) hD)
    | @impLImp Ω' X Y Z D hprem₁ hprem₂ ih₁ ih₂ =>
      intro Δ hΩ hΔ hD
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, hΩ'⟩ | ⟨hΔm, hΩ'⟩
      · have heq₁ : X ::ₘ (Y.imp Z) ::ₘ Ω' =
            (X ::ₘ (Y.imp Z) ::ₘ Γ.erase ((X.imp Y).imp Z)) + Δ := by
          rw [hΩ', Multiset.cons_add, Multiset.cons_add]
        have heq₂ : Z ::ₘ Ω' = (Z ::ₘ Γ.erase ((X.imp Y).imp Z)) + Δ := by
          rw [hΩ', Multiset.cons_add]
        have hA := ih _ (g4OptionLT_impLImp_left none hΓ) Δ hΔ (heq₁ ▸ hprem₁)
        have hE := ih _ (g4OptionLT_impLImp_right none hΓ) Δ D hΔ hD (heq₂ ▸ hprem₂)
        have hconj := pittsE_imp_impImp_of_mem q hcls hΓ (Δ := multisetTheory Δ)
        rw [← IntProvable.insert_iff]
        exact .mp (hE.mono (Set.subset_insert _ _))
          (.mp (.mp (hconj.mono (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))
            (hA.mono (Set.subset_insert _ _)))
      · have hq : q ∉ X.varSet ∧ q ∉ Y.varSet ∧ q ∉ Z.varSet := by
          have h := hΔ _ hΔm; simp only [varSet_imp, Set.mem_union, not_or] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
        have h1 := ih₁ (X ::ₘ (Y.imp Z) ::ₘ Δ.erase ((X.imp Y).imp Z))
          (by rw [hΩ', Multiset.add_cons, Multiset.add_cons])
          (forall_notMem_cons₂_erase hΔ hq.1 (by
            simp only [varSet_imp, Set.mem_union, not_or]; exact ⟨hq.2.1, hq.2.2⟩)) hq.2.1
        have h2 := ih₂ (Z ::ₘ Δ.erase ((X.imp Y).imp Z)) (by rw [hΩ', Multiset.add_cons])
          (forall_notMem_cons_erase hΔ hq.2.2) hD
        exact imp_of_multiset_impLImp hΔm h1 h2
  exact fun Δ D hΔ hD hd ↦ hinner hd Δ rfl hΔ hD

private lemma pittsAux_univ_irr_some (q : P)
    {Γ : Multiset (IntFormula P)} {C : IntFormula P}
    (hcls : classifyG4Context Γ = none)
    (hCform : (∃ r : P, C = var r) ∨ C = bot ∨ ∃ C₁ C₂ : IntFormula P, C = C₁.or C₂)
    (ih : ∀ y, G4OptionLT y (Γ, some C) → PittsUniv q y) :
    PittsUniv q (Γ, some C) := by
  have hirr : IsG4Irreducible Γ := isG4Irreducible_of_classifyG4Context_eq_none hcls
  let body : IntFormula P :=
    (pittsARightClause q Γ C (fun y _ ↦ pittsAux q y)).or
      (disjList (Γ.toList.attach.map (pittsALeftClause q Γ C (fun y _ ↦ pittsAux q y))))
  have hbodyEq : pittsAux q (Γ, some C) = (pittsAux q (Γ, none)).imp body := by
    rcases hCform with ⟨r, rfl⟩ | rfl | ⟨C₁, C₂, rfl⟩ <;>
      (rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls])
  have hVarBody : ∀ r' : P, C = var r' →
      (var r' ∈ Γ → ∀ Δ, IntProvable Δ body) ∧
      (r' ≠ q → ∀ Δ, IntProvable Δ ((var r').imp body)) := fun r' hC ↦ by
    subst hC
    refine ⟨fun hrΓ Δ ↦ .mp (.axD1 _ _) ?_, fun hrq Δ ↦ IntProvable.imp_trans ?_ (.axD1 _ _)⟩
    · simp only [pittsARightClause, hrΓ, ↓reduceIte]; exact IntProvable.top
    · by_cases hrΓ : var r' ∈ Γ
      · simp only [pittsARightClause, hrΓ, ↓reduceIte]; exact .mp (.axI1 _ _) IntProvable.top
      · simp only [pittsARightClause, hrΓ, hrq, ↓reduceIte]; exact IntProvable.imp_refl _
  have hOrBody : ∀ C₁' C₂' : IntFormula P, C = C₁'.or C₂' →
      ∀ Δ, IntProvable Δ ((pittsAux q (Γ, some C₁')).imp body) ∧
           IntProvable Δ ((pittsAux q (Γ, some C₂')).imp body) := fun C₁' C₂' hC Δ ↦ by
    subst hC
    exact ⟨(IntProvable.axD1 _ _).imp_trans (.axD1 _ _),
      (IntProvable.axD2 _ _).imp_trans (.axD1 _ _)⟩
  have hImpVarBody : ∀ p D, (var p).imp D ∈ Γ → p ≠ q →
      ∀ Δ, IntProvable Δ (((var p).and
        (pittsAux q (D ::ₘ Γ.erase ((var p).imp D), some C))).imp body) := fun p D hmem hpq Δ ↦ by
    have hm : (var p).and (pittsAux q (D ::ₘ Γ.erase ((var p).imp D), some C)) ∈
        Γ.toList.attach.map (pittsALeftClause q Γ C (fun y _ ↦ pittsAux q y)) := by
      refine List.mem_map.mpr
        ⟨⟨(var p).imp D, Multiset.mem_toList.mpr hmem⟩, List.mem_attach _ _, ?_⟩
      simp [pittsALeftClause, hpq]
    exact (intProvable_imp_disjList_of_mem hm).imp_trans (.axD2 _ _)
  have hImpImpBody : ∀ X Y D, ((X.imp Y).imp D) ∈ Γ →
      ∀ Δ, IntProvable Δ (((pittsAux q
        (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y)).and
        (pittsAux q (D ::ₘ Γ.erase ((X.imp Y).imp D), some C))).imp body) := fun X Y D hmem Δ ↦ by
    have hm : (pittsAux q (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y)).and
        (pittsAux q (D ::ₘ Γ.erase ((X.imp Y).imp D), some C)) ∈
        Γ.toList.attach.map (pittsALeftClause q Γ C (fun y _ ↦ pittsAux q y)) :=
      List.mem_map.mpr
        ⟨⟨(X.imp Y).imp D, Multiset.mem_toList.mpr hmem⟩, List.mem_attach _ _, rfl⟩
    exact (intProvable_imp_disjList_of_mem hm).imp_trans (.axD2 _ _)
  have hEuniv := ih (Γ, none) (g4OptionLT_none_some Γ C)
  have hinner : ∀ {Ω D} (_ : G4ip Ω D), D = C → ∀ Δ, Ω = Γ + Δ →
      (∀ θ ∈ Δ, q ∉ θ.varSet) →
      IntProvable (multisetTheory Δ) ((pittsAux q (Γ, none)).imp body) := by
    intro Ω D d
    induction d with
    | ax p Ω' =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hpΓ, _⟩ | ⟨hpΔ, _⟩
      · exact .mp (.axI1 _ _) ((hVarBody p hD.symm).1 hpΓ (multisetTheory Δ))
      · have hpq : p ≠ q := fun heq ↦ hΔ _ hpΔ (heq ▸ Set.mem_singleton p)
        exact .mp (.axI1 _ _) (.mp ((hVarBody p hD.symm).2 hpq (multisetTheory Δ)) (.hyp hpΔ))
    | botL Ω' D =>
      intro _ Δ hΩ _
      rcases multiset_cons_eq_add_cases hΩ with ⟨hbΓ, _⟩ | ⟨hbΔ, _⟩
      · exact (hirr.false (.bot hbΓ)).elim
      · exact .mp (.axI1 _ _) (.mp (.axEFQ _) (.hyp hbΔ))
    | @andL Ω' X Y D _ ihd =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.and X Y hΓ)).elim
      · have hXY : q ∉ X.varSet ∧ q ∉ Y.varSet := by
          have h := hΔ _ hΔm; simp only [varSet_and, Set.mem_union, not_or] at h; exact h
        exact provable_of_multiset_andL hΔm (ihd hD (X ::ₘ Y ::ₘ Δ.erase (X.and Y))
          (by rw [hΩ', Multiset.add_cons, Multiset.add_cons])
          (forall_notMem_cons₂_erase hΔ hXY.1 hXY.2))
    | andR _ _ _ _ | impR _ _ =>
      intro hD; rcases hCform with ⟨r, rfl⟩ | rfl | ⟨C₁, C₂, rfl⟩ <;> cases hD
    | @orL Ω' X Y D _ _ ih₁ ih₂ =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.or X Y hΓ)).elim
      · have hXY : q ∉ X.varSet ∧ q ∉ Y.varSet := by
          have h := hΔ _ hΔm; simp only [varSet_or, Set.mem_union, not_or] at h; exact h
        exact provable_of_multiset_orL hΔm
          (ih₁ hD (X ::ₘ Δ.erase (X.or Y)) (by rw [hΩ', Multiset.add_cons])
            (forall_notMem_cons_erase hΔ hXY.1))
          (ih₂ hD (Y ::ₘ Δ.erase (X.or Y)) (by rw [hΩ', Multiset.add_cons])
            (forall_notMem_cons_erase hΔ hXY.2))
    | @orR1 Ω' A B hprem _ =>
      intro hD Δ hΩ hΔ
      have hA : IntProvable (multisetTheory Δ) (pittsAux q (Γ, some A)) :=
        ih (Γ, some A) (hD ▸ g4OptionLT_or_left Γ A B) Δ hΔ (hΩ ▸ hprem)
      exact .mp (.axI1 _ _) (.mp (hOrBody A B hD.symm (multisetTheory Δ)).1 hA)
    | @orR2 Ω' A B hprem _ =>
      intro hD Δ hΩ hΔ
      have hB : IntProvable (multisetTheory Δ) (pittsAux q (Γ, some B)) :=
        ih (Γ, some B) (hD ▸ g4OptionLT_or_right Γ A B) Δ hΔ (hΩ ▸ hprem)
      exact .mp (.axI1 _ _) (.mp (hOrBody A B hD.symm (multisetTheory Δ)).2 hB)
    | @impLBot Ω' X D _ ihd =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.impBot X hΓ)).elim
      · exact (ihd hD (Δ.erase (bot.imp X)) hΩ'
          (fun θ hθ ↦ hΔ θ (Multiset.mem_of_mem_erase hθ))).mono
          fun _ h ↦ Multiset.mem_of_mem_erase h
    | @impLVar Ω' p X D hprem ihd =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hpΓ, hΩ1⟩ | ⟨hpΔ, hΩ1⟩
      · rcases multiset_cons_eq_add_cases hΩ1 with ⟨hiΓ, _⟩ | ⟨hiΔ, hΩ2⟩
        · exact (hirr.false (.impVar p X hpΓ (Multiset.mem_of_mem_erase hiΓ))).elim
        · have hq : p ≠ q ∧ q ∉ X.varSet := by
            have h := hΔ _ hiΔ
            simp only [varSet_imp, varSet_var, Set.mem_union, Set.mem_singleton_iff, not_or] at h
            exact ⟨Ne.symm h.1, h.2⟩
          have heq : var p ::ₘ X ::ₘ Ω' = Γ + (X ::ₘ Δ.erase ((var p).imp X)) := by
            rw [hΩ2, Multiset.cons_swap, ← Multiset.cons_add, Multiset.cons_erase hpΓ,
              Multiset.add_cons]
          exact provable_of_gamma_var_delta_imp q hcls hpΓ hiΔ hq.1
            (ihd hD (X ::ₘ Δ.erase ((var p).imp X)) heq (forall_notMem_cons_erase hΔ hq.2))
      · rcases multiset_cons_eq_add_cases hΩ1 with ⟨hiΓ, hΩ2⟩ | ⟨hiΔ, hΩ2⟩
        · have hpq : p ≠ q := fun heq ↦ hΔ _ hpΔ (heq ▸ Set.mem_singleton p)
          have heq : var p ::ₘ X ::ₘ Ω' = (X ::ₘ Γ.erase ((var p).imp X)) + Δ := by
            rw [hΩ2, Multiset.cons_swap, ← Multiset.add_cons, Multiset.cons_erase hpΔ,
              Multiset.cons_add]
          have hA := ih _ (g4OptionLT_ctx_impVar (some C) hiΓ) Δ hΔ (hD ▸ heq ▸ hprem)
          exact .mp (.axI1 _ _) (.mp (hImpVarBody p X hiΓ hpq (multisetTheory Δ))
            (IntProvable.and_intro (.hyp hpΔ) hA))
        · have hiΔ' : (var p).imp X ∈ Δ := Multiset.mem_of_mem_erase hiΔ
          exact provable_of_multiset_impLVar hpΔ hiΔ'
            (ihd hD (var p ::ₘ X ::ₘ (Δ.erase (var p)).erase ((var p).imp X))
              (by rw [hΩ2, Multiset.add_cons, Multiset.add_cons])
              (forall_notMem_cons₂_erase (fun θ hθ ↦ hΔ θ (Multiset.mem_of_mem_erase hθ))
                (hΔ _ hpΔ) (fun h ↦ hΔ _ hiΔ' (Or.inr h))))
    | @impLAnd Ω' X Y Z D _ ihd =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.impAnd X Y Z hΓ)).elim
      · have hq : q ∉ (X.imp (Y.imp Z)).varSet := by
          have h := hΔ _ hΔm
          simp only [varSet_imp, varSet_and, Set.union_assoc] at h ⊢; exact h
        exact provable_of_multiset_impLAnd hΔm
          (ihd hD ((X.imp (Y.imp Z)) ::ₘ Δ.erase ((X.and Y).imp Z))
            (by rw [hΩ', Multiset.add_cons]) (forall_notMem_cons_erase hΔ hq))
    | @impLOr Ω' X Y Z D _ ihd =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, _⟩ | ⟨hΔm, hΩ'⟩
      · exact (hirr.false (.impOr X Y Z hΓ)).elim
      · have hq : q ∉ (X.imp Z).varSet ∧ q ∉ (Y.imp Z).varSet := by
          have h := hΔ _ hΔm
          simp only [varSet_imp, varSet_or, Set.mem_union, not_or] at h ⊢
          exact ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩
        exact provable_of_multiset_impLOr hΔm
          (ihd hD ((X.imp Z) ::ₘ (Y.imp Z) ::ₘ Δ.erase ((X.or Y).imp Z))
            (by rw [hΩ', Multiset.add_cons, Multiset.add_cons])
            (forall_notMem_cons₂_erase hΔ hq.1 hq.2))
    | @impLImp Ω' X Y Z D hprem₁ hprem₂ _ ih₂ =>
      intro hD Δ hΩ hΔ
      rcases multiset_cons_eq_add_cases hΩ with ⟨hΓ, hΩ'⟩ | ⟨hΔm, hΩ'⟩
      · have heq₁ : X ::ₘ (Y.imp Z) ::ₘ Ω' =
            (X ::ₘ (Y.imp Z) ::ₘ Γ.erase ((X.imp Y).imp Z)) + Δ := by
          rw [hΩ', Multiset.cons_add, Multiset.cons_add]
        have heq₂ : Z ::ₘ Ω' = (Z ::ₘ Γ.erase ((X.imp Y).imp Z)) + Δ := by
          rw [hΩ', Multiset.cons_add]
        have hL := ih _ (g4OptionLT_impLImp_left (some C) hΓ) Δ hΔ (heq₁ ▸ hprem₁)
        have hR := ih _ (g4OptionLT_impLImp_right (some C) hΓ) Δ hΔ (hD ▸ heq₂ ▸ hprem₂)
        exact .mp (.axI1 _ _) (.mp (hImpImpBody X Y Z hΓ (multisetTheory Δ))
          (IntProvable.and_intro hL hR))
      · have hq : q ∉ X.varSet ∧ q ∉ Y.varSet ∧ q ∉ Z.varSet := by
          have h := hΔ _ hΔm; simp only [varSet_imp, Set.mem_union, not_or] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
        have h1 := hEuniv (X ::ₘ (Y.imp Z) ::ₘ Δ.erase ((X.imp Y).imp Z)) Y
          (forall_notMem_cons₂_erase hΔ hq.1 (by
            simp only [varSet_imp, Set.mem_union, not_or]; exact ⟨hq.2.1, hq.2.2⟩))
          hq.2.1 (by dsimp only; rw [Multiset.add_cons, Multiset.add_cons, ← hΩ']; exact hprem₁)
        have h2 := ih₂ hD (Z ::ₘ Δ.erase ((X.imp Y).imp Z)) (by rw [hΩ', Multiset.add_cons])
          (forall_notMem_cons_erase hΔ hq.2.2)
        exact imp_of_multiset_impLImp hΔm h1 h2
  exact fun Δ hΔ hd ↦ by rw [hbodyEq]; exact hinner hd rfl Δ rfl hΔ

private lemma pittsAux_univ (q : P)
    (s : Multiset (IntFormula P) × Option (IntFormula P)) : PittsUniv q s := by
  refine g4OptionLT_wf.induction (C := PittsUniv q) s ?_
  rintro ⟨Γ, o⟩ ih
  have htr_same : ∀ {Γ' : Multiset (IntFormula P)},
      G4OptionLT (Γ', o) (Γ, o) →
      (∀ Δ D, G4ip (Γ + Δ) D → G4ip (Γ' + Δ) D) →
      (pittsAux q (Γ, o) = pittsAux q (Γ', o)) → PittsUniv q (Γ, o) := by
    intro Γ' hlt htr heq
    cases o with
    | none => intro Δ D hΔ hD hd; rw [heq]; exact ih _ hlt Δ D hΔ hD (htr Δ D hd)
    | some C => intro Δ hΔ hd; rw [heq]; exact ih _ hlt Δ hΔ (htr Δ C hd)
  cases hcls : classifyG4Context Γ with
  | some r =>
    cases r with
    | bot hb =>
      cases o with
      | none =>
        intro Δ D _ _ _; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]; exact .axEFQ D
      | some C =>
        intro Δ _ _; rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]; exact IntProvable.top
    | and A B hab =>
      refine htr_same (g4OptionLT_ctx_and o hab) (fun Δ D h ↦ G4ip.transfer h fun θ hθ ↦ ?_)
        (by rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls])
      by_cases hθeq : θ = A.and B
      · subst hθeq; exact IntProvable.and_intro (.hyp (by simp)) (.hyp (by simp))
      · exact .hyp (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
          (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hθeq).mpr hθ)))))
    | or A B hab =>
      have htrA : ∀ Δ D, G4ip (Γ + Δ) D → G4ip ((A ::ₘ Γ.erase (A.or B)) + Δ) D :=
        fun Δ D h ↦ G4ip.transfer h fun θ hθ ↦ by
          by_cases hθeq : θ = A.or B
          · subst hθeq; exact .mp (.axD1 A B) (.hyp (by simp))
          · exact .hyp (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
              ((Multiset.mem_erase_of_ne hθeq).mpr hθ))))
      have htrB : ∀ Δ D, G4ip (Γ + Δ) D → G4ip ((B ::ₘ Γ.erase (A.or B)) + Δ) D :=
        fun Δ D h ↦ G4ip.transfer h fun θ hθ ↦ by
          by_cases hθeq : θ = A.or B
          · subst hθeq; exact .mp (.axD2 A B) (.hyp (by simp))
          · exact .hyp (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
              ((Multiset.mem_erase_of_ne hθeq).mpr hθ))))
      cases o with
      | none =>
        intro Δ D hΔ hD hd
        rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
        exact IntProvable.or_imp_iff.mpr
          ⟨ih _ (g4OptionLT_ctx_or_left none hab) Δ D hΔ hD (htrA Δ D hd),
           ih _ (g4OptionLT_ctx_or_right none hab) Δ D hΔ hD (htrB Δ D hd)⟩
      | some C =>
        intro Δ hΔ hd
        rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
        exact IntProvable.and_intro
          (ih _ (g4OptionLT_ctx_or_left (some C) hab) Δ hΔ (htrA Δ C hd))
          (ih _ (g4OptionLT_ctx_or_right (some C) hab) Δ hΔ (htrB Δ C hd))
    | impBot D hd =>
      refine htr_same (g4OptionLT_ctx_impBot o hd) (fun Δ C h ↦ G4ip.transfer h fun θ hθ ↦ ?_)
        (by rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls])
      by_cases hθeq : θ = bot.imp D
      · subst hθeq; exact .axEFQ D
      · exact .hyp (Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hθeq).mpr hθ)))
    | impVar p D _ hi =>
      refine htr_same (g4OptionLT_ctx_impVar o hi) (fun Δ C h ↦ G4ip.transfer h fun θ hθ ↦ ?_)
        (by rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls])
      by_cases hθeq : θ = (var p).imp D
      · subst hθeq; exact .mp (.axI1 D (var p)) (.hyp (by simp))
      · exact .hyp (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
          ((Multiset.mem_erase_of_ne hθeq).mpr hθ))))
    | impAnd A B D hd =>
      refine htr_same (g4OptionLT_ctx_impAnd o hd) (fun Δ C h ↦ G4ip.transfer h fun θ hθ ↦ ?_)
        (by rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls])
      by_cases hθeq : θ = (A.and B).imp D
      · subst hθeq; exact IntProvable.and_imp_iff.mpr (.hyp (by simp))
      · exact .hyp (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
          ((Multiset.mem_erase_of_ne hθeq).mpr hθ))))
    | impOr A B D hd =>
      refine htr_same (g4OptionLT_ctx_impOr o hd) (fun Δ C h ↦ G4ip.transfer h fun θ hθ ↦ ?_)
        (by rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls])
      by_cases hθeq : θ = (A.or B).imp D
      · subst hθeq; exact IntProvable.or_imp_iff.mpr ⟨.hyp (by simp), .hyp (by simp)⟩
      · exact .hyp (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
          (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hθeq).mpr hθ)))))
  | none =>
    cases o with
    | none => exact pittsAux_univ_irr_none q hcls ih
    | some C =>
      cases C with
      | and C₁ C₂ =>
        intro Δ hΔ hd
        rw [g4ip_iff_intProvable] at hd
        have h1 : G4ip (Γ + Δ) C₁ := (g4ip_iff_intProvable _ _).mpr (IntProvable.and_elim_left hd)
        have h2 : G4ip (Γ + Δ) C₂ := (g4ip_iff_intProvable _ _).mpr (IntProvable.and_elim_right hd)
        rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
        exact IntProvable.and_intro
          (ih _ (g4OptionLT_and_left Γ C₁ C₂) Δ hΔ h1) (ih _ (g4OptionLT_and_right Γ C₁ C₂) Δ hΔ h2)
      | imp C₁ C₂ =>
        intro Δ hΔ hd
        have h1 : G4ip ((C₁ ::ₘ Γ) + Δ) C₂ := by
          rw [g4ip_iff_intProvable, Multiset.cons_add, multisetTheory_cons, IntProvable.insert_iff]
          exact (g4ip_iff_intProvable _ _).mp hd
        rw [pittsAux_eq]; dsimp only [pittsStep]; rw [hcls]
        exact ih _ (g4OptionLT_impR Γ C₁ C₂) Δ hΔ h1
      | var r => exact pittsAux_univ_irr_some q hcls (Or.inl ⟨r, rfl⟩) ih
      | bot => exact pittsAux_univ_irr_some q hcls (Or.inr (Or.inl rfl)) ih
      | or C₁ C₂ => exact pittsAux_univ_irr_some q hcls (Or.inr (Or.inr ⟨C₁, C₂, rfl⟩)) ih

end PittsConstruction

private lemma exists_elimVarInt {P : Type u} (q : P) (φ : IntFormula P) :
    ∃ ψ : IntFormula P, ψ.varSet ⊆ φ.varSet \ {q} ∧
      IntProvable (∅ : Set (IntFormula P)) (φ.imp ψ) ∧
      ∀ χ : IntFormula P, q ∉ χ.varSet →
        IntProvable (∅ : Set (IntFormula P)) (φ.imp χ) →
        IntProvable (∅ : Set (IntFormula P)) (ψ.imp χ) := by
  classical
  refine ⟨pittsAux q ({φ}, none), ?_, ?_, fun χ hqχ hφχ ↦ ?_⟩
  · refine (pittsAux_varSet q ({φ}, none)).trans (Set.sdiff_subset_sdiff_left ?_)
    rintro p ⟨θ, hθ, hp⟩
    rcases Multiset.mem_singleton.mp hθ with rfl
    exact hp
  · have hs : IntProvable (multisetTheory ({φ} : Multiset (IntFormula P)))
        (pittsAux q ({φ}, none)) := pittsAux_sound q ({φ}, none)
    have hset : multisetTheory ({φ} : Multiset (IntFormula P)) = insert φ ∅ := by ext θ; simp
    rw [hset, IntProvable.insert_iff] at hs; exact hs
  · have hG : G4ip (({φ} : Multiset (IntFormula P)) + 0) χ := by
      rw [add_zero, g4ip_iff_intProvable]
      have hset : multisetTheory ({φ} : Multiset (IntFormula P)) = insert φ ∅ := by ext θ; simp
      rw [hset, IntProvable.insert_iff]; exact hφχ
    have hu := pittsAux_univ q ({φ}, none) 0 χ (by simp) hqχ hG
    rwa [multisetTheory_zero] at hu

end IntFormula

/-! ### Pitts's Theorem (Intuitionistic Uniform Post-Interpolation) -/

namespace IntProvable

/-- **Pitts's Theorem (1992)**: intuitionistic propositional logic has uniform post-interpolation.
For every set of allowed propositional variables `S : Set P` and every formula `φ : IntFormula P`,
there exists `ψ : IntFormula P` satisfying `IntFormula.IsIntUniformPostInterpolant S φ ψ`. -/
theorem exists_uniformPostInterpolant {P : Type u} (S : Set P) (φ : IntFormula P) :
    ∃ ψ : IntFormula P, φ.IsIntUniformPostInterpolant S ψ :=
  IntFormula.lift_single_var_elim
    (R := fun a b ↦ IntProvable (∅ : Set (IntFormula P)) (a.imp b))
    IntProvable.imp_refl IntProvable.imp_trans IntFormula.exists_elimVarInt S φ

end IntProvable

namespace IntFormula

/-- Chosen intuitionistic uniform post-interpolant of `φ` over the allowed atom set `S`. -/
noncomputable def intUniformPostInterpolant {P : Type u} (S : Set P) (φ : IntFormula P) :
    IntFormula P :=
  Classical.choose (IntProvable.exists_uniformPostInterpolant S φ)

/-- Specification of `IntFormula.intUniformPostInterpolant`: it satisfies
`IntFormula.IsIntUniformPostInterpolant S φ`. -/
theorem intUniformPostInterpolant_spec {P : Type u} (S : Set P) (φ : IntFormula P) :
    φ.IsIntUniformPostInterpolant S (φ.intUniformPostInterpolant S) :=
  Classical.choose_spec (IntProvable.exists_uniformPostInterpolant S φ)

/-! ### Concrete Non-Vacuity and Intuitionistic–Classical Separation Witnesses -/

section Witnesses

/-- Concrete witness: `var 0` is an intuitionistic uniform post-interpolant of `var 0 ∧ var 1`
over `{(0 : ℕ)}`. -/
theorem isIntUniformPostInterpolant_and_left :
    ((var (0 : ℕ)).and (var 1)).IsIntUniformPostInterpolant {(0 : ℕ)} (var 0) := by
  refine ⟨Set.Subset.rfl, IntProvable.axC1 _ _, fun χ hχ hφχ ↦ ?_⟩
  let σ : ℕ → IntFormula ℕ := fun n ↦ if n = 0 then var 0 else top
  have hsub := hφχ.bind σ
  rw [Set.image_empty, bind_imp, bind_and, bind_var, bind_var] at hsub
  have hχeq : χ.bind σ = χ := bind_eq_self_of_eq_var fun p hp ↦ by
    have hp0 : p = 0 := Set.mem_singleton_iff.mp (hχ hp)
    simp [σ, hp0]
  rw [hχeq] at hsub
  have hvar : IntProvable (∅ : Set (IntFormula ℕ)) ((var 0).imp ((var 0).and top)) :=
    IntProvable.imp_and_iff.mpr ⟨IntProvable.imp_refl _, .mp (.axI1 _ _) IntProvable.top⟩
  exact hvar.imp_trans (by simpa [σ] using hsub)

/-- Concrete witness: `var 0` is a classical uniform post-interpolant of `var 0 ∧ var 1`
over `{(0 : ℕ)}`. -/
theorem isClassicUniformPostInterpolant_and_left :
    ((var (0 : ℕ)).and (var 1)).IsClassicUniformPostInterpolant {(0 : ℕ)} (var 0) := by
  refine ⟨Set.Subset.rfl, ClassicIntProvable.axC1 _ _, fun χ hχ hφχ ↦ ?_⟩
  let σ : ℕ → IntFormula ℕ := fun n ↦ if n = 0 then var 0 else top
  have hsub := hφχ.bind σ
  rw [Set.image_empty, bind_imp, bind_and, bind_var, bind_var] at hsub
  have hχeq : χ.bind σ = χ := bind_eq_self_of_eq_var fun p hp ↦ by
    have hp0 : p = 0 := Set.mem_singleton_iff.mp (hχ hp)
    simp [σ, hp0]
  rw [hχeq] at hsub
  have hsub' : ClassicIntProvable (∅ : Set (IntFormula ℕ)) (((var 0).and top).imp χ) := by
    simpa [σ] using hsub
  have hvar : ClassicIntProvable (∅ : Set (IntFormula ℕ)) ((var 0).imp ((var 0).and top)) :=
    (IntProvable.imp_and_iff.mpr
      ⟨IntProvable.imp_refl _, .mp (.axI1 _ _) IntProvable.top⟩).toClassic
  exact IntProvable.imp_trans hvar hsub'

/-- Concrete intuitionistic witness: `¬¬p₀` is an intuitionistic uniform post-interpolant of
`(p₁ → p₀) ∧ (¬p₁ → p₀)` over `{0}`. -/
theorem isIntUniformPostInterpolant_cases_doubleNeg :
    (((var (1 : ℕ)).imp (var 0)).and ((var 1).neg.imp (var 0))).IsIntUniformPostInterpolant
      {(0 : ℕ)} (var 0).neg.neg := by
  refine ⟨by simp, ?_, fun χ hχ hφχ ↦ ?_⟩
  · rw [neg_def, neg_def, ← IntProvable.insert_iff, ← IntProvable.insert_iff]
    let Γ₀ : Set (IntFormula ℕ) :=
      insert (var (0 : ℕ)).neg (insert (((var 1).imp (var 0)).and ((var 1).neg.imp (var 0))) ∅)
    have h1 : IntProvable Γ₀ ((var 1).imp (var 0)) :=
      IntProvable.and_elim_left (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h2 : IntProvable Γ₀ ((var 1).neg.imp (var 0)) :=
      IntProvable.and_elim_right (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hnp0 : IntProvable Γ₀ (var 0).neg := .hyp (Set.mem_insert _ _)
    exact .mp hnp0 (.mp h2 (h1.imp_trans hnp0))
  · let σ : ℕ → IntFormula ℕ := fun n ↦ if n = 1 then var 0 else var n
    have hsub := hφχ.bind σ
    rw [Set.image_empty, bind_imp] at hsub
    have hχeq : χ.bind σ = χ := bind_eq_self_of_eq_var fun p hp ↦ by
      have hp0 : p = 0 := Set.mem_singleton_iff.mp (hχ hp)
      simp [σ, hp0]
    rw [hχeq] at hsub
    have hnn : IntProvable (∅ : Set (IntFormula ℕ))
        ((var 0).neg.neg.imp (((var 0).imp (var 0)).and ((var 0).neg.imp (var 0)))) := by
      refine IntProvable.imp_and_iff.mpr ⟨.mp (.axI1 _ _) (IntProvable.imp_refl _), ?_⟩
      rw [← IntProvable.insert_iff, ← IntProvable.insert_iff]
      exact .mp (.axEFQ _) (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _)))
    exact hnn.imp_trans (by simpa [σ] using hsub)

/-- Concrete classical witness: `p₀` is a classical uniform post-interpolant of
`(p₁ → p₀) ∧ (¬p₁ → p₀)` over `{0}`. -/
theorem isClassicUniformPostInterpolant_cases :
    (((var (1 : ℕ)).imp (var 0)).and ((var 1).neg.imp (var 0))).IsClassicUniformPostInterpolant
      {(0 : ℕ)} (var 0) := by
  refine ⟨Set.Subset.rfl, ?_, fun χ hχ hφχ ↦ ?_⟩
  · rw [← heytingValid_bool_iff_classicIntProvable, heytingValid_iff]
    intro v
    simp only [eval_imp, eval_and, eval_neg, eval_var]
    cases v 0 <;> cases v 1 <;> decide
  · rw [← heytingValid_bool_iff_classicIntProvable, heytingValid_iff] at hφχ ⊢
    intro v
    have hv := hφχ v
    simp only [eval_imp, eval_and, eval_neg, eval_var, himp_eq_top_iff] at hv ⊢
    cases hv0 : v 0
    · exact bot_le
    · rw [hv0] at hv
      have htrue : (v 1 ⇨ true) ⊓ ((v 1)ᶜ ⇨ true) = true := by cases v 1 <;> decide
      rwa [htrue] at hv

/-- Separation between intuitionistic and classical uniform post-interpolants: `p₀` is NOT an
intuitionistic uniform post-interpolant of `(p₁ → p₀) ∧ (¬p₁ → p₀)` over `{0}` (refuted on `Fin 3`),
whereas `¬¬p₀` is its intuitionistic uniform post-interpolant and `p₀` is its classical one. -/
theorem not_isIntUniformPostInterpolant_cases_var :
    ¬ (((var (1 : ℕ)).imp (var 0)).and ((var 1).neg.imp (var 0))).IsIntUniformPostInterpolant
        {(0 : ℕ)} (var 0) := by
  rintro ⟨_, himp, _⟩
  let inst : HeytingAlgebra (Fin 3) := (LinearOrder.toBiheytingAlgebra (Fin 3)).toHeytingAlgebra
  have heval := @IntProvable.eval_eq_top ℕ ∅ _ (Fin 3) inst (fun _ ↦ (1 : Fin 3)) himp
    (@modelsTheory_empty ℕ (Fin 3) inst _)
  exact (by decide : (((1 : Fin 3) ⇨ 1) ⊓ ((1 : Fin 3)ᶜ ⇨ 1) ⇨ (1 : Fin 3)) ≠ ⊤)
    (by simpa using heval)

end Witnesses
end IntFormula
