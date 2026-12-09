module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Greati, Sérgio Marcelino, Umberto
   Rivieccio, "Finite Hilbert systems for Weak Kleene logics", arXiv:2401.03265,
   https://arxiv.org/abs/2401.03265, DOI: https://doi.org/10.1007/s11225-023-10079-w. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.MatrixLogic.Calculi
public import PaperLib.Logic.MatrixLogic.Consequence
public import Papers.arxiv_2401_03265.Prerequisites.Logic.MatrixLogic.Disjunction
public import Papers.arxiv_2401_03265.Prerequisites.Logic.MatrixLogic.Monadic

/-!
# Propositional Signature $\Sigma_{\land\lor\neg}$, Algebras, and Weak Kleene Matrices

Formalization of Section 2 (`preliminaries.tex`) of Vitor Greati, Sérgio Marcelino, and
Umberto Rivieccio, *Finite Hilbert systems for Weak Kleene logics* (`arXiv:2401.03265`).

## Main declarations

- `WeakKleene.InfecBinOp`, `WeakKleene.InfecUnOp`, `WeakKleene.sigInfec`:
  the propositional signature $\Sigma_{\land\lor\neg}$ and term smart constructors
  `andTerm`, `orTerm`, `notTerm`, `impTerm`, and binary schemas `andBinSchema`, `orBinSchema`,
  `impBinSchema`.
- `WeakKleene.clMat`: the classical two-valued $\Sigma_{\land\lor\neg}$-matrix
  $\mathbb{M}_{\mathbf{CL}} = \langle \mathbf{B}, \{\mathbf{t}\} \rangle$.
- `WeakKleene.WeakKleeneVal`, `WeakKleene.pwkMat`, `WeakKleene.bkMat`:
  the three-valued carrier $B_{\mathbf{u}} = \{\mathbf{f}, \mathbf{u}, \mathbf{t}\}$, the
  infectious Weak Kleene algebra $\mathbf{B}_{\mathbf{u}}$, and the matrices
  $\mathbb{M}_{\mathbf{PWK}} = \langle \mathbf{B}_{\mathbf{u}}, \{\mathbf{u}, \mathbf{t}\} \rangle$
  and $\mathbb{M}_{\mathbf{BK}} = \langle \mathbf{B}_{\mathbf{u}}, \{\mathbf{t}\} \rangle$.
- `WeakKleene.infectious_value_propagates`, `WeakKleene.infectious_value_propagates_kAry`:
  infectious propagation of $\mathbf{u}$ across arbitrary derived operations
  (`the:infectious_value_propagates`).
- `WeakKleene.pwk_eq_left_variable_inclusion_cl`: characterization of $\mathbf{PWK}$ as the left
  variable inclusion companion of classical logic (`the:pwkcltheorem`).
- `WeakKleene.bk_eq_right_variable_inclusion_cl`: characterization of $\mathbf{BK}$ as the right
  variable inclusion companion of classical logic (`the:bkcltheorem`).

## Source correspondence

- `preliminaries.tex` (`arXiv:2401.03265`):
  - Signature $\Sigma_{\land\lor\neg}$, $\mathbf{B}$, $\mathbf{B}_{\mathbf{u}}$,
    $\mathbb{M}_{\mathbf{CL}}$, $\mathbb{M}_{\mathbf{PWK}}$, $\mathbb{M}_{\mathbf{BK}}$.
  - Proposition `\label{the:infectious_value_propagates}`.
  - Theorem `\label{the:pwkcltheorem}`.
  - Theorem `\label{the:bkcltheorem}`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

/-! ### Signature $\Sigma_{\land\lor\neg}$ and Formula Constructors -/

/-- Binary connective symbols of the infectious signature $\Sigma_{\land\lor\neg}$. -/
inductive InfecBinOp : Type
  /-- Conjunction $\land$. -/
  | land : InfecBinOp
  /-- Disjunction $\lor$. -/
  | lor : InfecBinOp
  deriving DecidableEq

instance : Fintype InfecBinOp :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .land else .lor
      invFun := fun | .land => true | .lor => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }

/-- Unary connective symbol of the infectious signature $\Sigma_{\land\lor\neg}$. -/
inductive InfecUnOp : Type
  /-- Negation $\neg$. -/
  | neg : InfecUnOp
  deriving DecidableEq

instance : Fintype InfecUnOp :=
  Fintype.ofEquiv Unit
    { toFun := fun _ ↦ .neg
      invFun := fun _ ↦ ()
      left_inv := fun () ↦ rfl
      right_inv := fun .neg ↦ rfl }

/-- The propositional signature $\Sigma_{\land\lor\neg} = \{\land, \lor, \neg\}$. -/
def sigInfec : Language.{0, 0} where
  Functions
    | 2 => InfecBinOp
    | 1 => InfecUnOp
    | _ => Empty
  Relations _ := Empty

/-- Canonical 2-ary conjunction symbol in `sigInfec.Functions 2`. -/
def sigInfec.land : sigInfec.Functions 2 := InfecBinOp.land

/-- Canonical 2-ary disjunction symbol in `sigInfec.Functions 2`. -/
def sigInfec.lor : sigInfec.Functions 2 := InfecBinOp.lor

/-- Canonical 1-ary negation symbol in `sigInfec.Functions 1`. -/
def sigInfec.neg : sigInfec.Functions 1 := InfecUnOp.neg

instance : Finite (Σ n, sigInfec.Functions n) := by
  have heq : (Σ n, sigInfec.Functions n) ≃ InfecUnOp ⊕ InfecBinOp :=
    { toFun := fun ⟨n, f⟩ ↦ match n, f with
        | 1, f => Sum.inl f
        | 2, f => Sum.inr f
        | 0, f => Empty.elim f
        | n + 3, f => Empty.elim f
      invFun := Sum.elim (fun f ↦ ⟨1, f⟩) (fun f ↦ ⟨2, f⟩)
      left_inv := fun ⟨n, f⟩ ↦ by
        rcases n with _ | _ | _ | n
        · exact Empty.elim f
        · rfl
        · rfl
        · exact Empty.elim f
      right_inv := fun x ↦ by
        rcases x with f | f <;> rfl }
  exact Finite.of_equiv (InfecUnOp ⊕ InfecBinOp) heq.symm

section SyntaxConstructors

variable {α β : Type*}

/-- Conjunction formula $\varphi \land \psi$ in $\Sigma_{\land\lor\neg}$. -/
def andTerm (φ ψ : sigInfec.Term α) : sigInfec.Term α :=
  Term.func sigInfec.land ![φ, ψ]

/-- Disjunction formula $\varphi \lor \psi$ in $\Sigma_{\land\lor\neg}$. -/
def orTerm (φ ψ : sigInfec.Term α) : sigInfec.Term α :=
  Term.func sigInfec.lor ![φ, ψ]

/-- Negation formula $\neg\varphi$ in $\Sigma_{\land\lor\neg}$. -/
def notTerm (φ : sigInfec.Term α) : sigInfec.Term α :=
  Term.func sigInfec.neg ![φ]

/-- Derived material implication abbreviation $\varphi \to \psi := \neg\varphi \lor \psi$. -/
def impTerm (φ ψ : sigInfec.Term α) : sigInfec.Term α :=
  orTerm (notTerm φ) ψ

/-- Binary conjunction schema $x_0 \land x_1$ over `Fin 2`. -/
def andBinSchema : sigInfec.Term (Fin 2) :=
  andTerm (Term.var 0) (Term.var 1)

/-- Binary disjunction schema $x_0 \lor x_1$ over `Fin 2`. -/
def orBinSchema : sigInfec.Term (Fin 2) :=
  orTerm (Term.var 0) (Term.var 1)

/-- Binary material-implication schema $x_0 \to x_1 := \neg x_0 \lor x_1$ over `Fin 2`. -/
def impBinSchema : sigInfec.Term (Fin 2) :=
  impTerm (Term.var 0) (Term.var 1)

/-- Definitional expansion of `impTerm` into `orTerm (notTerm φ) ψ`. -/
theorem impTerm_eq (φ ψ : sigInfec.Term α) : impTerm φ ψ = orTerm (notTerm φ) ψ := rfl

@[simp, grind =]
theorem subst_var_eq (x : α) (σ : α → sigInfec.Term β) :
    (Term.var x).subst σ = σ x := rfl

@[simp, grind =]
theorem subst_andTerm (φ ψ : sigInfec.Term α) (σ : α → sigInfec.Term β) :
    (andTerm φ ψ).subst σ = andTerm (φ.subst σ) (ψ.subst σ) := by
  dsimp only [andTerm, Term.subst]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem subst_orTerm (φ ψ : sigInfec.Term α) (σ : α → sigInfec.Term β) :
    (orTerm φ ψ).subst σ = orTerm (φ.subst σ) (ψ.subst σ) := by
  dsimp only [orTerm, Term.subst]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem subst_notTerm (φ : sigInfec.Term α) (σ : α → sigInfec.Term β) :
    (notTerm φ).subst σ = notTerm (φ.subst σ) := by
  dsimp only [notTerm, Term.subst]
  congr 1
  ext i
  fin_cases i
  rfl

@[simp, grind =]
theorem subst_impTerm (φ ψ : sigInfec.Term α) (σ : α → sigInfec.Term β) :
    (impTerm φ ψ).subst σ = impTerm (φ.subst σ) (ψ.subst σ) := by
  dsimp only [impTerm]
  rw [subst_orTerm, subst_notTerm]

@[simp, grind =]
theorem andBinSchema_applyBin (φ ψ : sigInfec.Term α) :
    andBinSchema.applyBin φ ψ = andTerm φ ψ := by
  rw [Term.applyBin_def, andBinSchema, subst_andTerm]
  rfl

@[simp, grind =]
theorem orBinSchema_applyBin (φ ψ : sigInfec.Term α) :
    orBinSchema.applyBin φ ψ = orTerm φ ψ := by
  rw [Term.applyBin_def, orBinSchema, subst_orTerm]
  rfl

@[simp, grind =]
theorem impBinSchema_applyBin (φ ψ : sigInfec.Term α) :
    impBinSchema.applyBin φ ψ = impTerm φ ψ := by
  rw [Term.applyBin_def, impBinSchema, subst_impTerm]
  rfl

@[simp, grind =]
theorem vars_andTerm (φ ψ : sigInfec.Term α) :
    (andTerm φ ψ).vars = φ.vars ∪ ψ.vars := by
  ext x
  rw [andTerm, Term.vars_func]
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hx | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

@[simp, grind =]
theorem vars_orTerm (φ ψ : sigInfec.Term α) :
    (orTerm φ ψ).vars = φ.vars ∪ ψ.vars := by
  ext x
  rw [orTerm, Term.vars_func]
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hx | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

@[simp, grind =]
theorem vars_notTerm (φ : sigInfec.Term α) :
    (notTerm φ).vars = φ.vars := by
  ext x
  rw [notTerm, Term.vars_func]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exact hi
  · intro hx
    exact ⟨0, hx⟩

@[simp, grind =]
theorem vars_impTerm (φ ψ : sigInfec.Term α) :
    (impTerm φ ψ).vars = φ.vars ∪ ψ.vars := by
  simp only [impTerm, vars_orTerm, vars_notTerm]

/-- Subformulas of `andTerm φ ψ` are `{andTerm φ ψ}` union those of `φ` and `ψ`. -/
theorem isSubterm_andTerm_iff {s φ ψ : sigInfec.Term α} :
    s.IsSubterm (andTerm φ ψ) ↔ s = andTerm φ ψ ∨ s.IsSubterm φ ∨ s.IsSubterm ψ := by
  rw [andTerm, Term.isSubterm_func_iff]
  constructor
  · rintro (rfl | ⟨i, hi⟩)
    · exact Or.inl rfl
    · fin_cases i
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
  · rintro (rfl | h | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩

/-- Subformulas of `orTerm φ ψ` are `{orTerm φ ψ}` union those of `φ` and `ψ`. -/
theorem isSubterm_orTerm_iff {s φ ψ : sigInfec.Term α} :
    s.IsSubterm (orTerm φ ψ) ↔ s = orTerm φ ψ ∨ s.IsSubterm φ ∨ s.IsSubterm ψ := by
  rw [orTerm, Term.isSubterm_func_iff]
  constructor
  · rintro (rfl | ⟨i, hi⟩)
    · exact Or.inl rfl
    · fin_cases i
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
  · rintro (rfl | h | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩

/-- Subformulas of `notTerm φ` are `{notTerm φ}` union those of `φ`. -/
theorem isSubterm_notTerm_iff {s φ : sigInfec.Term α} :
    s.IsSubterm (notTerm φ) ↔ s = notTerm φ ∨ s.IsSubterm φ := by
  rw [notTerm, Term.isSubterm_func_iff]
  constructor
  · rintro (rfl | ⟨i, hi⟩)
    · exact Or.inl rfl
    · fin_cases i
      exact Or.inr hi
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, h⟩

@[simp]
theorem var_ne_notTerm (p : α) (φ : sigInfec.Term α) : Term.var p ≠ notTerm φ := by
  intro h; cases h

@[simp]
theorem notTerm_ne_var (φ : sigInfec.Term α) (p : α) : notTerm φ ≠ Term.var p := by
  intro h; cases h

@[simp]
theorem var_ne_andTerm (p : α) (φ ψ : sigInfec.Term α) : Term.var p ≠ andTerm φ ψ := by
  intro h; cases h

@[simp]
theorem andTerm_ne_var (φ ψ : sigInfec.Term α) (p : α) : andTerm φ ψ ≠ Term.var p := by
  intro h; cases h

@[simp]
theorem var_ne_orTerm (p : α) (φ ψ : sigInfec.Term α) : Term.var p ≠ orTerm φ ψ := by
  intro h; cases h

@[simp]
theorem orTerm_ne_var (φ ψ : sigInfec.Term α) (p : α) : orTerm φ ψ ≠ Term.var p := by
  intro h; cases h

@[simp]
theorem notTerm_ne_andTerm (φ ψ χ : sigInfec.Term α) : notTerm φ ≠ andTerm ψ χ := by
  intro h; cases h

@[simp]
theorem andTerm_ne_notTerm (ψ χ φ : sigInfec.Term α) : andTerm ψ χ ≠ notTerm φ := by
  intro h; cases h

@[simp]
theorem notTerm_ne_orTerm (φ ψ χ : sigInfec.Term α) : notTerm φ ≠ orTerm ψ χ := by
  intro h; cases h

@[simp]
theorem orTerm_ne_notTerm (ψ χ φ : sigInfec.Term α) : orTerm ψ χ ≠ notTerm φ := by
  intro h; cases h

@[simp]
theorem andTerm_ne_orTerm (φ₁ ψ₁ φ₂ ψ₂ : sigInfec.Term α) :
    andTerm φ₁ ψ₁ ≠ orTerm φ₂ ψ₂ := by
  intro h
  have hf := congrArg
    (fun t : sigInfec.Term α ↦ match t with
      | .func (l := 2) InfecBinOp.land _ => True
      | _ => False) h
  simp only [andTerm, orTerm, sigInfec.land, sigInfec.lor, eq_iff_iff, true_iff] at hf

@[simp]
theorem orTerm_ne_andTerm (φ₁ ψ₁ φ₂ ψ₂ : sigInfec.Term α) :
    orTerm φ₁ ψ₁ ≠ andTerm φ₂ ψ₂ :=
  (andTerm_ne_orTerm φ₂ ψ₂ φ₁ ψ₁).symm

@[simp]
theorem notTerm_inj {φ ψ : sigInfec.Term α} : notTerm φ = notTerm ψ ↔ φ = ψ := by
  refine ⟨fun h ↦ ?_, congrArg notTerm⟩
  exact congrArg (fun t : sigInfec.Term α ↦ match t with
    | .func (l := 1) _ ts => ts 0
    | _ => φ) h

@[simp]
theorem andTerm_inj {φ₁ ψ₁ φ₂ ψ₂ : sigInfec.Term α} :
    andTerm φ₁ ψ₁ = andTerm φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · exact congrArg (fun t : sigInfec.Term α ↦ match t with
      | .func (l := 2) _ ts => ts 0
      | _ => φ₁) h
  · exact congrArg (fun t : sigInfec.Term α ↦ match t with
      | .func (l := 2) _ ts => ts 1
      | _ => ψ₁) h

@[simp]
theorem orTerm_inj {φ₁ ψ₁ φ₂ ψ₂ : sigInfec.Term α} :
    orTerm φ₁ ψ₁ = orTerm φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · exact congrArg (fun t : sigInfec.Term α ↦ match t with
      | .func (l := 2) _ ts => ts 0
      | _ => φ₁) h
  · exact congrArg (fun t : sigInfec.Term α ↦ match t with
      | .func (l := 2) _ ts => ts 1
      | _ => ψ₁) h

/-- Every $\Sigma_{\land\lor\neg}$-formula contains at least one propositional variable because
$\Sigma_{\land\lor\neg}$ has no nullary constants. -/
theorem term_vars_nonempty (t : sigInfec.Term α) : t.vars.Nonempty := by
  induction t with
  | var p => exact ⟨p, by simp only [Term.vars_var, Set.mem_singleton_iff]⟩
  | @func n f ts ih =>
    rcases n with _ | _ | _ | n
    · exact Empty.elim f
    · obtain ⟨p, hp⟩ := ih 0
      exact ⟨p, by simp only [Term.vars_func, Set.mem_iUnion]; exact ⟨0, hp⟩⟩
    · obtain ⟨p, hp⟩ := ih 0
      exact ⟨p, by simp only [Term.vars_func, Set.mem_iUnion]; exact ⟨0, hp⟩⟩
    · exact Empty.elim f

/-- Induction principle for $\Sigma_{\land\lor\neg}$-terms into `Prop` along variables, negation,
conjunction, and disjunction. -/
@[elab_as_elim]
theorem sigInfec_term_ind {motive : sigInfec.Term α → Prop}
    (var : ∀ p, motive (Term.var p))
    (not : ∀ φ, motive φ → motive (notTerm φ))
    (and : ∀ φ ψ, motive φ → motive ψ → motive (andTerm φ ψ))
    (or : ∀ φ ψ, motive φ → motive ψ → motive (orTerm φ ψ))
    (t : sigInfec.Term α) : motive t := by
  induction t with
  | var p => exact var p
  | @func n f ts ih =>
    rcases n with _ | _ | _ | n
    · exact Empty.elim f
    · cases f
      have hts : ts = ![ts 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hts]
      exact not (ts 0) (ih 0)
    · have hts : ts = ![ts 0, ts 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hts]
      cases f
      · exact and (ts 0) (ts 1) (ih 0) (ih 1)
      · exact or (ts 0) (ts 1) (ih 0) (ih 1)
    · exact Empty.elim f

/-- Helper eliminating function applications in `sigInfecTermRec`. -/
def sigInfecTermRecFunc {motive : sigInfec.Term α → Sort*}
    (not : ∀ φ, motive φ → motive (notTerm φ))
    (and : ∀ φ ψ, motive φ → motive ψ → motive (andTerm φ ψ))
    (or : ∀ φ ψ, motive φ → motive ψ → motive (orTerm φ ψ)) :
    ∀ {n : ℕ} (f : sigInfec.Functions n) (ts : Fin n → sigInfec.Term α),
      (∀ i, motive (ts i)) → motive (Term.func f ts)
  | 1, InfecUnOp.neg, ts, ih =>
    have hts : ts = ![ts 0] := funext fun i ↦ by fin_cases i; rfl
    hts ▸ not (ts 0) (ih 0)
  | 2, InfecBinOp.land, ts, ih =>
    have hts : ts = ![ts 0, ts 1] := funext fun i ↦ by fin_cases i <;> rfl
    hts ▸ and (ts 0) (ts 1) (ih 0) (ih 1)
  | 2, InfecBinOp.lor, ts, ih =>
    have hts : ts = ![ts 0, ts 1] := funext fun i ↦ by fin_cases i <;> rfl
    hts ▸ or (ts 0) (ts 1) (ih 0) (ih 1)
  | 0, f, _, _ => Empty.elim f
  | _ + 3, f, _, _ => Empty.elim f

/-- Recursion principle for $\Sigma_{\land\lor\neg}$-terms into `Sort*` along variables, negation,
conjunction, and disjunction. -/
@[elab_as_elim]
def sigInfecTermRec {motive : sigInfec.Term α → Sort*}
    (var : ∀ p, motive (Term.var p))
    (not : ∀ φ, motive φ → motive (notTerm φ))
    (and : ∀ φ ψ, motive φ → motive ψ → motive (andTerm φ ψ))
    (or : ∀ φ ψ, motive φ → motive ψ → motive (orTerm φ ψ)) :
    ∀ t : sigInfec.Term α, motive t
  | .var p => var p
  | .func f ts =>
    sigInfecTermRecFunc not and or f ts fun i ↦
      sigInfecTermRec var not and or (ts i)

@[simp]
theorem sigInfecTermRec_var {motive : sigInfec.Term α → Sort*}
    (var : ∀ p, motive (Term.var p))
    (not : ∀ φ, motive φ → motive (notTerm φ))
    (and : ∀ φ ψ, motive φ → motive ψ → motive (andTerm φ ψ))
    (or : ∀ φ ψ, motive φ → motive ψ → motive (orTerm φ ψ)) (p : α) :
    sigInfecTermRec var not and or (Term.var p) = var p := rfl

@[simp]
theorem sigInfecTermRec_not {C : Sort*}
    (var : α → C) (not : sigInfec.Term α → C → C)
    (and : sigInfec.Term α → sigInfec.Term α → C → C → C)
    (or : sigInfec.Term α → sigInfec.Term α → C → C → C) (φ : sigInfec.Term α) :
    sigInfecTermRec (motive := fun _ ↦ C) var not and or (notTerm φ) =
      not φ (sigInfecTermRec (motive := fun _ ↦ C) var not and or φ) := by
  dsimp only [notTerm, sigInfec.neg, sigInfecTermRec, sigInfecTermRecFunc]
  rfl

@[simp]
theorem sigInfecTermRec_and {C : Sort*}
    (var : α → C) (not : sigInfec.Term α → C → C)
    (and : sigInfec.Term α → sigInfec.Term α → C → C → C)
    (or : sigInfec.Term α → sigInfec.Term α → C → C → C) (φ ψ : sigInfec.Term α) :
    sigInfecTermRec (motive := fun _ ↦ C) var not and or (andTerm φ ψ) =
      and φ ψ (sigInfecTermRec (motive := fun _ ↦ C) var not and or φ)
        (sigInfecTermRec (motive := fun _ ↦ C) var not and or ψ) := by
  dsimp only [andTerm, sigInfec.land, sigInfecTermRec, sigInfecTermRecFunc]
  rfl

@[simp]
theorem sigInfecTermRec_or {C : Sort*}
    (var : α → C) (not : sigInfec.Term α → C → C)
    (and : sigInfec.Term α → sigInfec.Term α → C → C → C)
    (or : sigInfec.Term α → sigInfec.Term α → C → C → C) (φ ψ : sigInfec.Term α) :
    sigInfecTermRec (motive := fun _ ↦ C) var not and or (orTerm φ ψ) =
      or φ ψ (sigInfecTermRec (motive := fun _ ↦ C) var not and or φ)
        (sigInfecTermRec (motive := fun _ ↦ C) var not and or ψ) := by
  dsimp only [orTerm, sigInfec.lor, sigInfecTermRec, sigInfecTermRecFunc]
  rfl

end SyntaxConstructors

/-! ### Classical Algebra $\mathbf{B}$ and Matrix $\mathbb{M}_{\mathbf{CL}}$ -/

section ClassicalMatrix

/-- The standard two-element Boolean $\Sigma_{\land\lor\neg}$-algebra $\mathbf{B}$. -/
instance : sigInfec.Structure Bool where
  funMap := fun {n} f x ↦ match n, f with
    | 2, InfecBinOp.land => x 0 && x 1
    | 2, InfecBinOp.lor => x 0 || x 1
    | 1, InfecUnOp.neg => !(x 0)
    | 0, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

@[simp, grind =]
theorem realize_andTerm_bool {α : Type*} (φ ψ : sigInfec.Term α) (v : α → Bool) :
    (andTerm φ ψ).realize v = (φ.realize v && ψ.realize v) := rfl

@[simp, grind =]
theorem realize_orTerm_bool {α : Type*} (φ ψ : sigInfec.Term α) (v : α → Bool) :
    (orTerm φ ψ).realize v = (φ.realize v || ψ.realize v) := rfl

@[simp, grind =]
theorem realize_notTerm_bool {α : Type*} (φ : sigInfec.Term α) (v : α → Bool) :
    (notTerm φ).realize v = !(φ.realize v) := rfl

@[simp, grind =]
theorem realize_impTerm_bool {α : Type*} (φ ψ : sigInfec.Term α) (v : α → Bool) :
    (impTerm φ ψ).realize v = (!(φ.realize v) || ψ.realize v) := rfl

/-- The classical two-valued $\Sigma_{\land\lor\neg}$-matrix
$\mathbb{M}_{\mathbf{CL}} = \langle \mathbf{B}, \{\mathbf{t}\} \rangle$. -/
def clMat : LogicalMatrix sigInfec Bool where
  designated := {true}

@[simp, grind =]
theorem mem_clMat_designated_iff (b : Bool) : b ∈ clMat.designated ↔ b = true := Iff.rfl

end ClassicalMatrix

/-! ### Three-Valued Weak Kleene Algebra $\mathbf{B}_{\mathbf{u}}$ and Matrices
$\mathbb{M}_{\mathbf{PWK}}$, $\mathbb{M}_{\mathbf{BK}}$ -/

section WeakKleeneMatrices

/-- Three-valued Weak Kleene truth values $B_{\mathbf{u}} = \{\mathbf{f}, \mathbf{u}, \mathbf{t}\}$.
-/
inductive WeakKleeneVal : Type
  /-- Falsum $\mathbf{f}$. -/
  | f : WeakKleeneVal
  /-- Nonsensical / infectious intermediate value $\mathbf{u}$. -/
  | u : WeakKleeneVal
  /-- Truth $\mathbf{t}$. -/
  | t : WeakKleeneVal
  deriving DecidableEq, Inhabited

instance : Fintype WeakKleeneVal :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | 0 => .f | 1 => .u | 2 => .t
      invFun := fun | .f => 0 | .u => 1 | .t => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Embed classical `Bool` into `WeakKleeneVal` (`false ↦ f`, `true ↦ t`). -/
def WeakKleeneVal.ofBool : Bool → WeakKleeneVal
  | false => .f
  | true => .t

/-- Project `WeakKleeneVal` to `Bool`, mapping `.t` to `true` and `.f`, `.u` to `false`. -/
def WeakKleeneVal.toBool : WeakKleeneVal → Bool
  | .t => true
  | .f => false
  | .u => false

@[simp, grind =]
theorem WeakKleeneVal.ofBool_false : WeakKleeneVal.ofBool false = .f := rfl

@[simp, grind =]
theorem WeakKleeneVal.ofBool_true : WeakKleeneVal.ofBool true = .t := rfl

@[simp, grind =]
theorem WeakKleeneVal.toBool_f : WeakKleeneVal.toBool .f = false := rfl

@[simp, grind =]
theorem WeakKleeneVal.toBool_u : WeakKleeneVal.toBool .u = false := rfl

@[simp, grind =]
theorem WeakKleeneVal.toBool_t : WeakKleeneVal.toBool .t = true := rfl

@[simp, grind =]
theorem WeakKleeneVal.toBool_ofBool (b : Bool) : (WeakKleeneVal.ofBool b).toBool = b := by
  cases b <;> rfl

/-- On classical values (`x ≠ .u`), `ofBool x.toBool` recovers `x`. -/
theorem WeakKleeneVal.ofBool_toBool_of_ne_u {x : WeakKleeneVal} (hx : x ≠ .u) :
    WeakKleeneVal.ofBool x.toBool = x := by
  cases x
  · rfl
  · exact absurd rfl hx
  · rfl

/-- Weak Kleene infectious conjunction in $\mathbf{B}_{\mathbf{u}}$. -/
def WeakKleeneVal.and : WeakKleeneVal → WeakKleeneVal → WeakKleeneVal
  | .u, _ => .u
  | _, .u => .u
  | .f, _ => .f
  | _, .f => .f
  | .t, .t => .t

/-- Weak Kleene infectious disjunction in $\mathbf{B}_{\mathbf{u}}$. -/
def WeakKleeneVal.or : WeakKleeneVal → WeakKleeneVal → WeakKleeneVal
  | .u, _ => .u
  | _, .u => .u
  | .t, _ => .t
  | _, .t => .t
  | .f, .f => .f

/-- Weak Kleene negation in $\mathbf{B}_{\mathbf{u}}$. -/
def WeakKleeneVal.not : WeakKleeneVal → WeakKleeneVal
  | .f => .t
  | .u => .u
  | .t => .f

@[simp, grind =]
theorem WeakKleeneVal.and_ofBool (a b : Bool) :
    WeakKleeneVal.and (.ofBool a) (.ofBool b) = .ofBool (a && b) := by
  cases a <;> cases b <;> rfl

@[simp, grind =]
theorem WeakKleeneVal.or_ofBool (a b : Bool) :
    WeakKleeneVal.or (.ofBool a) (.ofBool b) = .ofBool (a || b) := by
  cases a <;> cases b <;> rfl

@[simp, grind =]
theorem WeakKleeneVal.not_ofBool (a : Bool) :
    WeakKleeneVal.not (.ofBool a) = .ofBool (!a) := by
  cases a <;> rfl

@[simp]
theorem WeakKleeneVal.and_f_f : WeakKleeneVal.and .f .f = .f := rfl

@[simp]
theorem WeakKleeneVal.and_f_t : WeakKleeneVal.and .f .t = .f := rfl

@[simp]
theorem WeakKleeneVal.and_t_f : WeakKleeneVal.and .t .f = .f := rfl

@[simp]
theorem WeakKleeneVal.and_t_t : WeakKleeneVal.and .t .t = .t := rfl

@[simp]
theorem WeakKleeneVal.or_f_f : WeakKleeneVal.or .f .f = .f := rfl

@[simp]
theorem WeakKleeneVal.or_f_t : WeakKleeneVal.or .f .t = .t := rfl

@[simp]
theorem WeakKleeneVal.or_t_f : WeakKleeneVal.or .t .f = .t := rfl

@[simp]
theorem WeakKleeneVal.or_t_t : WeakKleeneVal.or .t .t = .t := rfl

@[simp]
theorem WeakKleeneVal.and_u_left (x : WeakKleeneVal) : WeakKleeneVal.and .u x = .u := rfl

@[simp]
theorem WeakKleeneVal.and_u_right (x : WeakKleeneVal) : WeakKleeneVal.and x .u = .u := by
  cases x <;> rfl

@[simp]
theorem WeakKleeneVal.or_u_left (x : WeakKleeneVal) : WeakKleeneVal.or .u x = .u := rfl

@[simp]
theorem WeakKleeneVal.or_u_right (x : WeakKleeneVal) : WeakKleeneVal.or x .u = .u := by
  cases x <;> rfl

@[simp]
theorem WeakKleeneVal.not_u : WeakKleeneVal.not .u = .u := rfl

@[simp]
theorem WeakKleeneVal.and_eq_u_iff (x y : WeakKleeneVal) :
    WeakKleeneVal.and x y = .u ↔ x = .u ∨ y = .u := by
  cases x <;> cases y <;> simp

@[simp]
theorem WeakKleeneVal.or_eq_u_iff (x y : WeakKleeneVal) :
    WeakKleeneVal.or x y = .u ↔ x = .u ∨ y = .u := by
  cases x <;> cases y <;> simp

@[simp]
theorem WeakKleeneVal.not_eq_u_iff (x : WeakKleeneVal) :
    WeakKleeneVal.not x = .u ↔ x = .u := by
  cases x <;> simp [WeakKleeneVal.not]

@[simp]
theorem WeakKleeneVal.not_f : WeakKleeneVal.not .f = .t := rfl

@[simp]
theorem WeakKleeneVal.not_t : WeakKleeneVal.not .t = .f := rfl

@[simp]
theorem WeakKleeneVal.not_not (x : WeakKleeneVal) : x.not.not = x := by
  cases x <;> rfl

theorem WeakKleeneVal.not_eq_t_iff (x : WeakKleeneVal) :
    x.not = .t ↔ x = .f := by
  cases x <;> simp

theorem WeakKleeneVal.not_eq_f_iff (x : WeakKleeneVal) :
    x.not = .f ↔ x = .t := by
  cases x <;> simp

theorem WeakKleeneVal.and_eq_t_iff (x y : WeakKleeneVal) :
    x.and y = .t ↔ x = .t ∧ y = .t := by
  cases x <;> cases y <;> simp

theorem WeakKleeneVal.and_eq_f_iff (x y : WeakKleeneVal) :
    x.and y = .f ↔ (x = .f ∧ y ≠ .u) ∨ (x ≠ .u ∧ y = .f) := by
  cases x <;> cases y <;> simp

theorem WeakKleeneVal.or_eq_f_iff (x y : WeakKleeneVal) :
    x.or y = .f ↔ x = .f ∧ y = .f := by
  cases x <;> cases y <;> simp

theorem WeakKleeneVal.or_eq_t_iff (x y : WeakKleeneVal) :
    x.or y = .t ↔ (x = .t ∧ y ≠ .u) ∨ (x ≠ .u ∧ y = .t) := by
  cases x <;> cases y <;> simp

theorem WeakKleeneVal.and_comm (x y : WeakKleeneVal) : x.and y = y.and x := by
  cases x <;> cases y <;> rfl

theorem WeakKleeneVal.or_comm (x y : WeakKleeneVal) : x.or y = y.or x := by
  cases x <;> cases y <;> rfl

/-- The three-valued Weak Kleene $\Sigma_{\land\lor\neg}$-algebra $\mathbf{B}_{\mathbf{u}}$. -/
instance : sigInfec.Structure WeakKleeneVal where
  funMap := fun {n} f x ↦ match n, f with
    | 2, InfecBinOp.land => WeakKleeneVal.and (x 0) (x 1)
    | 2, InfecBinOp.lor => WeakKleeneVal.or (x 0) (x 1)
    | 1, InfecUnOp.neg => WeakKleeneVal.not (x 0)
    | 0, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

@[simp, grind =]
theorem realize_andTerm_wk {α : Type*} (φ ψ : sigInfec.Term α) (v : α → WeakKleeneVal) :
    (andTerm φ ψ).realize v = WeakKleeneVal.and (φ.realize v) (ψ.realize v) := rfl

@[simp, grind =]
theorem realize_orTerm_wk {α : Type*} (φ ψ : sigInfec.Term α) (v : α → WeakKleeneVal) :
    (orTerm φ ψ).realize v = WeakKleeneVal.or (φ.realize v) (ψ.realize v) := rfl

@[simp, grind =]
theorem realize_notTerm_wk {α : Type*} (φ : sigInfec.Term α) (v : α → WeakKleeneVal) :
    (notTerm φ).realize v = WeakKleeneVal.not (φ.realize v) := rfl

@[simp, grind =]
theorem realize_impTerm_wk {α : Type*} (φ ψ : sigInfec.Term α) (v : α → WeakKleeneVal) :
    (impTerm φ ψ).realize v =
      WeakKleeneVal.or (WeakKleeneVal.not (φ.realize v)) (ψ.realize v) := rfl

/-- The primitive operation tables of $\mathbf{B}_{\mathbf{u}}$ agree with $\mathbf{B}$ on
classical inputs $\{\mathbf{f}, \mathbf{t}\}^k$ and return $\mathbf{u}$ otherwise. -/
theorem funMap_wk_eq {n : ℕ} (f : sigInfec.Functions n) (a : Fin n → WeakKleeneVal) :
    ((∀ i, a i ≠ .u) →
        Structure.funMap f a =
          WeakKleeneVal.ofBool (Structure.funMap f (fun i ↦ (a i).toBool))) ∧
      ((∃ i, a i = .u) → Structure.funMap f a = .u) := by
  constructor
  · intro ha
    rcases n with _ | _ | _ | n
    · exact Empty.elim f
    · cases f
      change WeakKleeneVal.not (a 0) = WeakKleeneVal.ofBool !(a 0).toBool
      rw [← WeakKleeneVal.not_ofBool, WeakKleeneVal.ofBool_toBool_of_ne_u (ha 0)]
    · cases f
      · change WeakKleeneVal.and (a 0) (a 1) =
            WeakKleeneVal.ofBool ((a 0).toBool && (a 1).toBool)
        rw [← WeakKleeneVal.and_ofBool,
          WeakKleeneVal.ofBool_toBool_of_ne_u (ha 0),
          WeakKleeneVal.ofBool_toBool_of_ne_u (ha 1)]
      · change WeakKleeneVal.or (a 0) (a 1) =
            WeakKleeneVal.ofBool ((a 0).toBool || (a 1).toBool)
        rw [← WeakKleeneVal.or_ofBool,
          WeakKleeneVal.ofBool_toBool_of_ne_u (ha 0),
          WeakKleeneVal.ofBool_toBool_of_ne_u (ha 1)]
    · exact Empty.elim f
  · rintro ⟨i, hi⟩
    rcases n with _ | _ | _ | n
    · exact Empty.elim f
    · cases f
      fin_cases i
      have h0 : a 0 = .u := hi
      change WeakKleeneVal.not (a 0) = .u
      rw [h0, WeakKleeneVal.not_u]
    · cases f
      · fin_cases i
        · have h0 : a 0 = .u := hi
          change WeakKleeneVal.and (a 0) (a 1) = .u
          rw [h0, WeakKleeneVal.and_u_left]
        · have h1 : a 1 = .u := hi
          change WeakKleeneVal.and (a 0) (a 1) = .u
          rw [h1, WeakKleeneVal.and_u_right]
      · fin_cases i
        · have h0 : a 0 = .u := hi
          change WeakKleeneVal.or (a 0) (a 1) = .u
          rw [h0, WeakKleeneVal.or_u_left]
        · have h1 : a 1 = .u := hi
          change WeakKleeneVal.or (a 0) (a 1) = .u
          rw [h1, WeakKleeneVal.or_u_right]
    · exact Empty.elim f

/-- Paraconsistent Weak Kleene matrix
$\mathbb{M}_{\mathbf{PWK}} = \langle \mathbf{B}_{\mathbf{u}}, \{\mathbf{u}, \mathbf{t}\} \rangle$.
-/
def pwkMat : LogicalMatrix sigInfec WeakKleeneVal where
  designated := {.u, .t}

/-- Bochvar–Kleene matrix
$\mathbb{M}_{\mathbf{BK}} = \langle \mathbf{B}_{\mathbf{u}}, \{\mathbf{t}\} \rangle$. -/
def bkMat : LogicalMatrix sigInfec WeakKleeneVal where
  designated := {.t}

@[simp, grind =]
theorem mem_pwkMat_designated_iff (x : WeakKleeneVal) :
    x ∈ pwkMat.designated ↔ x = .u ∨ x = .t := Iff.rfl

@[simp, grind =]
theorem mem_bkMat_designated_iff (x : WeakKleeneVal) :
    x ∈ bkMat.designated ↔ x = .t := Iff.rfl

/-- Alternative characterization of designation in $\mathbb{M}_{\mathbf{PWK}}$ via non-falsity. -/
theorem mem_pwkMat_designated_iff_ne_f (x : WeakKleeneVal) :
    x ∈ pwkMat.designated ↔ x ≠ .f := by
  cases x <;> simp

end WeakKleeneMatrices

/-! ### Infectious Value Propagation and Variable-Inclusion Companions -/

section CompanionTheorems

variable {P : Type*}

/-- **Infectious Value Propagation** (`preliminaries.tex`, `the:infectious_value_propagates`,
valuation form): in $\mathbf{B}_{\mathbf{u}}$, a formula evaluates to $\mathbf{u}$ iff at least
one variable occurring in it evaluates to $\mathbf{u}$. -/
theorem realize_wk_eq_u_iff (φ : sigInfec.Term P) (v : P → WeakKleeneVal) :
    φ.realize v = .u ↔ ∃ p ∈ φ.vars, v p = .u := by
  induction φ using sigInfec_term_ind with
  | var p => simp only [Term.realize_var, Term.vars_var, Set.mem_singleton_iff, exists_eq_left]
  | not φ ih =>
    simp only [realize_notTerm_wk, WeakKleeneVal.not_eq_u_iff, vars_notTerm, ih]
  | and φ ψ ihφ ihψ =>
    simp only [realize_andTerm_wk, WeakKleeneVal.and_eq_u_iff, vars_andTerm, Set.mem_union,
      ihφ, ihψ]
    constructor
    · rintro (⟨p, hp, hvp⟩ | ⟨p, hp, hvp⟩)
      · exact ⟨p, Or.inl hp, hvp⟩
      · exact ⟨p, Or.inr hp, hvp⟩
    · rintro ⟨p, hp | hp, hvp⟩
      · exact Or.inl ⟨p, hp, hvp⟩
      · exact Or.inr ⟨p, hp, hvp⟩
  | or φ ψ ihφ ihψ =>
    simp only [realize_orTerm_wk, WeakKleeneVal.or_eq_u_iff, vars_orTerm, Set.mem_union, ihφ, ihψ]
    constructor
    · rintro (⟨p, hp, hvp⟩ | ⟨p, hp, hvp⟩)
      · exact ⟨p, Or.inl hp, hvp⟩
      · exact ⟨p, Or.inr hp, hvp⟩
    · rintro ⟨p, hp | hp, hvp⟩
      · exact Or.inl ⟨p, hp, hvp⟩
      · exact Or.inr ⟨p, hp, hvp⟩

/-- When all variables in $\varphi$ take classical values $\{\mathbf{f}, \mathbf{t}\}$,
$\mathbf{B}_{\mathbf{u}}$ agrees with the classical Boolean algebra $\mathbf{B}$. -/
theorem realize_wk_eq_ofBool_of_ne_u {φ : sigInfec.Term P} {v : P → WeakKleeneVal}
    (hv : ∀ p ∈ φ.vars, v p ≠ .u) :
    φ.realize v = WeakKleeneVal.ofBool (φ.realize fun p ↦ (v p).toBool) := by
  induction φ using sigInfec_term_ind with
  | var p =>
    simp only [Term.realize_var]
    exact (WeakKleeneVal.ofBool_toBool_of_ne_u (hv p (by simp))).symm
  | not φ ih =>
    simp only [realize_notTerm_wk, realize_notTerm_bool]
    rw [ih fun p hp ↦ hv p (by simpa using hp), WeakKleeneVal.not_ofBool]
  | and φ ψ ihφ ihψ =>
    simp only [realize_andTerm_wk, realize_andTerm_bool]
    rw [ihφ fun p hp ↦ hv p (by simp [hp]),
      ihψ fun p hp ↦ hv p (by simp [hp]),
      WeakKleeneVal.and_ofBool]
  | or φ ψ ihφ ihψ =>
    simp only [realize_orTerm_wk, realize_orTerm_bool]
    rw [ihφ fun p hp ↦ hv p (by simp [hp]),
      ihψ fun p hp ↦ hv p (by simp [hp]),
      WeakKleeneVal.or_ofBool]

/-- **Infectious Value Propagation** (`preliminaries.tex`, `the:infectious_value_propagates`):
combined valuation characterization on $\varphi$. -/
theorem infectious_value_propagates (φ : sigInfec.Term P) (v : P → WeakKleeneVal) :
    ((∀ p ∈ φ.vars, v p ≠ .u) →
        φ.realize v = WeakKleeneVal.ofBool (φ.realize fun p ↦ (v p).toBool)) ∧
      ((∃ p ∈ φ.vars, v p = .u) → φ.realize v = .u) :=
  ⟨realize_wk_eq_ofBool_of_ne_u, (realize_wk_eq_u_iff φ v).mpr⟩

/-- **$k$-ary Derived-Operation Infectious Propagation**
(`preliminaries.tex`, `the:infectious_value_propagates`): if $p_0,\ldots,p_{k-1}$ are exactly the
variables occurring in $\varphi$, then $\varphi_{\mathbf{B}_{\mathbf{u}}}(\vec{a})$ agrees with
$\varphi_{\mathbf{B}}(\vec{a})$ when $\vec{a} \in \{\mathbf{f},\mathbf{t}\}^k$ and equals
$\mathbf{u}$ otherwise. -/
theorem infectious_value_propagates_kAry {k : ℕ} (φ : sigInfec.Term (Fin k))
    (hvars : ∀ i : Fin k, i ∈ φ.vars) (a : Fin k → WeakKleeneVal) :
    ((∀ i : Fin k, a i ≠ .u) →
        φ.realize a = WeakKleeneVal.ofBool (φ.realize fun i ↦ (a i).toBool)) ∧
      ((∃ i : Fin k, a i = .u) → φ.realize a = .u) :=
  ⟨fun ha ↦ realize_wk_eq_ofBool_of_ne_u fun i _ ↦ ha i,
   fun ⟨i, hi⟩ ↦ (realize_wk_eq_u_iff φ a).mpr ⟨i, hvars i, hi⟩⟩

/-- **PWK as Left Variable Inclusion Companion of CL**
(`preliminaries.tex`, `the:pwkcltheorem`):
$\Phi \vdash_{\mathbf{PWK}} \psi$ iff there exists $\Phi' \subseteq \Phi$ with
$\mathsf{props}[\Phi'] \subseteq \mathsf{props}(\psi)$ and $\Phi' \vdash_{\mathbf{CL}} \psi$. -/
theorem pwk_eq_left_variable_inclusion_cl (Γ : Set (sigInfec.Term P)) (ψ : sigInfec.Term P) :
    pwkMat.setFmlaRel P Γ ψ ↔
      ∃ Γ' ⊆ Γ, (∀ γ ∈ Γ', γ.vars ⊆ ψ.vars) ∧ clMat.setFmlaRel P Γ' ψ := by
  classical
  constructor
  · intro hpwk
    refine ⟨{γ ∈ Γ | γ.vars ⊆ ψ.vars}, fun _ h ↦ h.1, fun _ h ↦ h.2, ?_⟩
    rw [LogicalMatrix.setFmlaRel_iff]
    intro vb hvb
    let v : P → WeakKleeneVal := fun p ↦
      if p ∈ ψ.vars then WeakKleeneVal.ofBool (vb p) else .u
    have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ pwkMat.designated := by
      intro γ hγ
      by_cases hsub : γ.vars ⊆ ψ.vars
      · have hne : ∀ p ∈ γ.vars, v p ≠ .u := by
          intro p hp
          have hpψ : p ∈ ψ.vars := hsub hp
          simp only [v, hpψ, ↓reduceIte, ne_eq]
          cases vb p <;> simp
        have hvb' : γ.realize (fun p ↦ (v p).toBool) = true := by
          have hcongr : Set.EqOn (fun p ↦ (v p).toBool) vb γ.vars := by
            intro p hp
            have hpψ : p ∈ ψ.vars := hsub hp
            simp only [v, hpψ, ↓reduceIte, WeakKleeneVal.toBool_ofBool]
          rw [Term.realize_congr_vars hcongr]
          exact hvb γ ⟨hγ, hsub⟩
        rw [realize_wk_eq_ofBool_of_ne_u hne, hvb', WeakKleeneVal.ofBool_true]
        simp only [mem_pwkMat_designated_iff, or_true]
      · obtain ⟨p, hpγ, hpψ⟩ := Set.not_subset.mp hsub
        have hvp : v p = .u := by simp only [v, hpψ, ↓reduceIte]
        have hu : γ.realize v = .u := (realize_wk_eq_u_iff γ v).mpr ⟨p, hpγ, hvp⟩
        rw [hu]
        simp only [mem_pwkMat_designated_iff, true_or]
    have hψD : ψ.realize v ∈ pwkMat.designated :=
      (LogicalMatrix.setFmlaRel_iff pwkMat).mp hpwk v hvΓ
    have hneψ : ∀ p ∈ ψ.vars, v p ≠ .u := by
      intro p hp
      simp only [v, hp, ↓reduceIte, ne_eq]
      cases vb p <;> simp
    have hψb : ψ.realize (fun p ↦ (v p).toBool) = ψ.realize vb := by
      refine Term.realize_congr_vars fun p hp ↦ ?_
      simp only [v, hp, ↓reduceIte, WeakKleeneVal.toBool_ofBool]
    rw [realize_wk_eq_ofBool_of_ne_u hneψ, hψb, mem_pwkMat_designated_iff] at hψD
    cases hb : ψ.realize vb
    · rw [hb, WeakKleeneVal.ofBool_false] at hψD
      rcases hψD with h | h <;> cases h
    · rfl
  · rintro ⟨Γ', hΓ', hvars, hcl⟩
    rw [LogicalMatrix.setFmlaRel_iff]
    intro v hvΓ
    by_cases hu : ∃ p ∈ ψ.vars, v p = .u
    · rw [(realize_wk_eq_u_iff ψ v).mpr hu]
      simp only [mem_pwkMat_designated_iff, true_or]
    · push Not at hu
      have hvb : ∀ γ ∈ Γ', γ.realize (fun p ↦ (v p).toBool) ∈ clMat.designated := by
        intro γ hγ
        have hγne : ∀ p ∈ γ.vars, v p ≠ .u := fun p hp ↦ hu p (hvars γ hγ hp)
        have hγD : γ.realize v ∈ pwkMat.designated := hvΓ γ (hΓ' hγ)
        rw [realize_wk_eq_ofBool_of_ne_u hγne, mem_pwkMat_designated_iff] at hγD
        rw [mem_clMat_designated_iff]
        cases hb : γ.realize (fun p ↦ (v p).toBool)
        · rw [hb, WeakKleeneVal.ofBool_false] at hγD
          rcases hγD with h | h <;> cases h
        · rfl
      have hψcl : ψ.realize (fun p ↦ (v p).toBool) = true :=
        (mem_clMat_designated_iff _).mp ((LogicalMatrix.setFmlaRel_iff clMat).mp hcl _ hvb)
      rw [realize_wk_eq_ofBool_of_ne_u hu, hψcl, WeakKleeneVal.ofBool_true]
      simp only [mem_pwkMat_designated_iff, or_true]

/-- Classical satisfaction characterizes non-explosiveness in $\mathbf{CL}$. -/
theorem not_isExplosive_cl_iff_exists_model (Γ : Set (sigInfec.Term P)) [Nonempty P] :
    ¬ IsExplosive (clMat.setFmlaRel P) Γ ↔
      ∃ vb : P → Bool, ∀ γ ∈ Γ, γ.realize vb = true := by
  constructor
  · intro hne
    rw [isExplosive_iff] at hne
    push Not at hne
    rcases hne with ⟨φ, hnot⟩
    rw [LogicalMatrix.setFmlaRel_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨vb, hvb, _⟩
    exact ⟨vb, fun γ hγ ↦ (mem_clMat_designated_iff _).mp (hvb γ hγ)⟩
  · rintro ⟨vb, hvb⟩ hexp
    obtain ⟨p⟩ := ‹Nonempty P›
    have hbad := hexp (andTerm (Term.var p) (notTerm (Term.var p))) vb fun γ hγ ↦
      (mem_clMat_designated_iff _).mpr (hvb γ hγ)
    rw [mem_clMat_designated_iff, realize_andTerm_bool, realize_notTerm_bool, Term.realize_var,
      Bool.and_not_self] at hbad
    cases hbad

private lemma realize_toBool_eq_true_of_mem_bkMat {φ : sigInfec.Term P} {v : P → WeakKleeneVal}
    (hD : φ.realize v ∈ bkMat.designated) :
    φ.realize (fun p ↦ (v p).toBool) = true := by
  rw [mem_bkMat_designated_iff] at hD
  have hne : ∀ p ∈ φ.vars, v p ≠ .u := by
    intro p hp hvp
    have hu : φ.realize v = .u := (realize_wk_eq_u_iff φ v).mpr ⟨p, hp, hvp⟩
    rw [hu] at hD
    cases hD
  rw [realize_wk_eq_ofBool_of_ne_u hne] at hD
  cases hb : φ.realize (fun p ↦ (v p).toBool)
  · rw [hb, WeakKleeneVal.ofBool_false] at hD
    cases hD
  · rfl

/-- **BK as Right Variable Inclusion Companion of CL**
(`preliminaries.tex`, `the:bkcltheorem`):
$\Phi \vdash_{\mathbf{BK}} \psi$ iff either $\Phi \vdash_{\mathbf{CL}} \psi$ and
$\mathsf{props}(\psi) \subseteq \mathsf{props}[\Phi]$, or $\Phi$ is
$\vdash_{\mathbf{CL}}$-explosive.
-/
theorem bk_eq_right_variable_inclusion_cl (Γ : Set (sigInfec.Term P)) (ψ : sigInfec.Term P) :
    bkMat.setFmlaRel P Γ ψ ↔
      (clMat.setFmlaRel P Γ ψ ∧ ψ.vars ⊆ ⋃ γ ∈ Γ, γ.vars) ∨
        IsExplosive (clMat.setFmlaRel P) Γ := by
  classical
  obtain ⟨p₀, _⟩ := term_vars_nonempty ψ
  have : Nonempty P := ⟨p₀⟩
  constructor
  · intro hbk
    by_cases hsat : ∃ vb : P → Bool, ∀ γ ∈ Γ, γ.realize vb = true
    · left
      rcases hsat with ⟨vb₀, hvb₀⟩
      constructor
      · rw [LogicalMatrix.setFmlaRel_iff]
        intro vb hvb
        let v : P → WeakKleeneVal := fun p ↦ WeakKleeneVal.ofBool (vb p)
        have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ bkMat.designated := by
          intro γ hγ
          have hne : ∀ p ∈ γ.vars, v p ≠ .u := fun p _ ↦ by
            simp only [v]
            cases vb p <;> simp
          have htoBool : (fun p ↦ (v p).toBool) = vb :=
            funext fun p ↦ WeakKleeneVal.toBool_ofBool (vb p)
          rw [realize_wk_eq_ofBool_of_ne_u hne, htoBool,
            (mem_clMat_designated_iff _).mp (hvb γ hγ)]
          rfl
        have hψD := (LogicalMatrix.setFmlaRel_iff bkMat).mp hbk v hvΓ
        have hneψ : ∀ p ∈ ψ.vars, v p ≠ .u := fun p _ ↦ by
          simp only [v]
          cases vb p <;> simp
        have htoBool : (fun p ↦ (v p).toBool) = vb :=
          funext fun p ↦ WeakKleeneVal.toBool_ofBool (vb p)
        rw [realize_wk_eq_ofBool_of_ne_u hneψ, htoBool, mem_bkMat_designated_iff] at hψD
        rw [mem_clMat_designated_iff]
        cases hb : ψ.realize vb
        · rw [hb, WeakKleeneVal.ofBool_false] at hψD
          cases hψD
        · rfl
      · intro p hpψ
        by_contra hpΓ
        let v : P → WeakKleeneVal := fun q ↦ if q = p then .u else WeakKleeneVal.ofBool (vb₀ q)
        have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ bkMat.designated := by
          intro γ hγ
          have hpγ : p ∉ γ.vars := fun hmem ↦ hpΓ (Set.mem_biUnion hγ hmem)
          have hne : ∀ q ∈ γ.vars, v q ≠ .u := by
            intro q hq
            have hqp : q ≠ p := fun heq ↦ hpγ (heq ▸ hq)
            simp only [v, hqp, ↓reduceIte]
            cases vb₀ q <;> simp
          have hcongr : Set.EqOn (fun q ↦ (v q).toBool) vb₀ γ.vars := by
            intro q hq
            have hqp : q ≠ p := fun heq ↦ hpγ (heq ▸ hq)
            simp only [v, hqp, ↓reduceIte, WeakKleeneVal.toBool_ofBool]
          rw [realize_wk_eq_ofBool_of_ne_u hne, Term.realize_congr_vars hcongr, hvb₀ γ hγ]
          rfl
        have hψD := (LogicalMatrix.setFmlaRel_iff bkMat).mp hbk v hvΓ
        have hψu : ψ.realize v = .u :=
          (realize_wk_eq_u_iff ψ v).mpr ⟨p, hpψ, by simp only [v, ↓reduceIte]⟩
        rw [hψu, mem_bkMat_designated_iff] at hψD
        cases hψD
    · right
      rw [isExplosive_iff]
      intro φ
      rw [LogicalMatrix.setFmlaRel_iff]
      intro vb hvb
      exact False.elim (hsat ⟨vb, fun γ hγ ↦ (mem_clMat_designated_iff _).mp (hvb γ hγ)⟩)
  · rintro (⟨hcl, hvars⟩ | hexp)
    · rw [LogicalMatrix.setFmlaRel_iff]
      intro v hvΓ
      have hv_ne : ∀ p ∈ ψ.vars, v p ≠ .u := by
        intro p hpψ hvp
        have hpU := hvars hpψ
        simp only [Set.mem_iUnion, exists_prop] at hpU
        rcases hpU with ⟨γ, hγΓ, hpγ⟩
        have hγu : γ.realize v = .u := (realize_wk_eq_u_iff γ v).mpr ⟨p, hpγ, hvp⟩
        have hγD := hvΓ γ hγΓ
        rw [hγu, mem_bkMat_designated_iff] at hγD
        cases hγD
      have hvb : ∀ γ ∈ Γ, γ.realize (fun p ↦ (v p).toBool) ∈ clMat.designated := fun γ hγΓ ↦
        (mem_clMat_designated_iff _).mpr (realize_toBool_eq_true_of_mem_bkMat (hvΓ γ hγΓ))
      have hψcl : ψ.realize (fun p ↦ (v p).toBool) = true :=
        (mem_clMat_designated_iff _).mp ((LogicalMatrix.setFmlaRel_iff clMat).mp hcl _ hvb)
      rw [realize_wk_eq_ofBool_of_ne_u hv_ne, hψcl, WeakKleeneVal.ofBool_true]
      rfl
    · rw [LogicalMatrix.setFmlaRel_iff]
      intro v hvΓ
      exfalso
      refine (not_isExplosive_cl_iff_exists_model Γ).mpr ⟨fun p ↦ (v p).toBool, ?_⟩ hexp
      intro γ hγΓ
      exact realize_toBool_eq_true_of_mem_bkMat (hvΓ γ hγΓ)

end CompanionTheorems

end WeakKleene
