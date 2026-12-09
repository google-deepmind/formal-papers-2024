module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Standefer, Shay Allen Logan, Thomas
   Macaulay Ferguson, "Topics, Non-Uniform Substitutions, and Variable Sharing",
   arXiv:2409.08942v1, https://arxiv.org/abs/2409.08942v1, DOI:
   https://doi.org/10.1017/s1755020325100725. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08942.Prerequisites.Logic.NonClassical.RelevantLogic.Hilbert
public import Papers.arxiv_2409_08942.FaithfulSubstitutions

/-!
# Hilbert Lericone Invariance and Lericone-Sensitive Semantic Consequence

Hilbert-style lericone-substitution invariance for Fuhrmann's logic $\mathbf{BM}$
(`bmProvable_lericoneSubst_apply_eps`) and faithful lericone-substitution invariance for Routley and
Meyer's logic $\mathbf{B}$ (`bProvable_lericoneSubst_apply_eps`), lericone-sensitive truth-value
assignments (`LericoneAssign`, `LericoneAssign.eval`), faithful assignments and canonical
$\tilde{t}$-normalization (`LericoneAssign.IsFaithful`, `LericoneAssign.faithfulNormalize`,
`LericoneAssign.eval_faithfulNormalize_eq_faithfulNorm`), and the semantic consequence relations and
valid formula sets (`LericoneEntails`, `IsClassicallyLericoneValid`, `clvLogic`,
`FaithfulLericoneEntails`, `IsFaithfullyLericoneValid`, `clvSimLogic`) under standard Lean axioms.

## Main declarations

- `bmProvable_lericoneSubst_apply_eps`, `bProvable_lericoneSubst_apply_eps`.
- `LericoneAssign`, `LericoneAssign.eval`, `LericoneAssign.evalCFreeVariant`,
  `LericoneAssign.Satisfies`, `LericoneAssign.IsFaithful`,
  `LericoneAssign.isFaithful_of_eq_faithfulNorm`, `LericoneAssign.faithfulNormalize`,
  `LericoneAssign.eval_faithfulNormalize_eq_faithfulNorm`,
  `LericoneAssign.exists_isFaithful_ne_faithfulNorm`.
- `LericoneEntails`, `IsClassicallyLericoneValid`, `clvLogic`, `FaithfulLericoneEntails`,
  `faithfulLericoneEntails_iff_eq_faithfulNorm`, `IsFaithfullyLericoneValid`, `clvSimLogic`.

## Source correspondence

Formalizes Hilbert lericone invariance and semantic assignment definitions of Shawn Standefer, Shay
Allen Logan, and Thomas Macaulay Ferguson, *Topics, Non-Uniform Substitutions, and Variable Sharing*
(`arXiv:2409.08942v1`, `main.tex`):

- Theorem 1 (, `main.tex` lines 371–386) & Theorem 2 (`main.tex` lines
  405–419): `bmProvable_lericoneSubst_apply_eps`, `bProvable_lericoneSubst_apply_eps`.
- Section 4.1 (`main.tex` lines 468–496) & Section 4.4 (`main.tex` lines 869–878):
  `LericoneAssign`, `LericoneAssign.eval`, `LericoneAssign.evalCFreeVariant`,
  `LericoneAssign.Satisfies`, `LericoneAssign.IsFaithful`,
  `LericoneAssign.isFaithful_of_eq_faithfulNorm`, `LericoneAssign.faithfulNormalize`,
  `LericoneAssign.eval_faithfulNormalize_eq_faithfulNorm`, `LericoneEntails`,
  `IsClassicallyLericoneValid`, `clvLogic`, `FaithfulLericoneEntails`, `IsFaithfullyLericoneValid`,
  `clvSimLogic`.

## Formalization Notes

- Section 4.1, conditional evaluation clause (`main.tex` lines 475–480): the printed clause for
  $f(\overline{x}, A \to B)$ writes $\sup(1 - f(c\overline{x}, A), f(c\overline{x}, B))$ "if
  $\overline{x}$ is $c$-free" rather than $\sup(1 - f(c, A), f(c, B))$ "if $\overline{x} =
  \varepsilon$" (matching Definition 6 on line 290, Lemma 6 on line 535, and Section 5 tableau
  rules on lines 987–1006). For nonempty $c$-free $\overline{x}$, $c\overline{x} \notin
  \mathsf{LRCN}$; even reading $c\overline{x}$ as $\overline{x}c$
  (`LericoneAssign.evalCFreeVariant`) validates $\neg\neg(p_0 \to p_0)$ while
  $\neg\neg(p_0 \to p_0) \notin \mathbf{CL}^{\mathsf{LRCN}}$ (proved in `CLV.lean`).
  `LericoneAssign.eval` uses the intended $\overline{x} = \varepsilon$ guard.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Hilbert Lericone Invariance for $\mathbf{BM}$ and $\mathbf{B}$ -/

section HilbertInvariance

variable {α : Type u} {β : Type v}

/-- If $\varphi$ is provable in $\mathbf{BM}$, then for every lericone substitution $\sigma$,
$\sigma(\varepsilon, \varphi)$ is provable in $\mathbf{BM}$. -/
theorem bmProvable_lericoneSubst_apply_eps {φ : RelevantFormula α} (h : BMProvable φ)
    (σ : LericoneSubst α β) : BMProvable (σ.apply .eps φ) := by
  induction h generalizing β with
  | a1 A => exact .a1 (σ.apply .c A)
  | a2Left A B => exact .a2Left (σ.apply .c A) (σ.apply .c B)
  | a2Right A B => exact .a2Right (σ.apply .c A) (σ.apply .c B)
  | a3Left A B => exact .a3Left (σ.apply .c A) (σ.apply .c B)
  | a3Right A B => exact .a3Right (σ.apply .c A) (σ.apply .c B)
  | a4 A B C => exact .a4 (σ.apply .c A) (σ.apply .c B) (σ.apply .c C)
  | a5 A B C => exact .a5 (σ.apply (.l .c) A) (σ.apply (.r .c) B) (σ.apply (.r .c) C)
  | a6 A B C => exact .a6 (σ.apply (.l .c) A) (σ.apply (.l .c) B) (σ.apply (.r .c) C)
  | a7 A B => exact .a7 (σ.apply (.n .c) A) (σ.apply (.n .c) B)
  | a8 A B => exact .a8 (σ.apply (.n .c) A) (σ.apply (.n .c) B)
  | r1 _ _ ih₁ ih₂ => exact .r1 (ih₁ σ) (ih₂ σ)
  | r2 _ _ ihA ihAB =>
    rename_i A B _ _
    let τ : LericoneSubst α β := fun y a ↦
      match y.dropTrailingC? with | some x => σ x.cTransform a | none => σ .eps a
    have hτ : ∀ (x : Lrn) (a : α), τ x.snocC a = σ x.cTransform a := fun x a ↦ by simp [τ]
    have himp := ihAB τ
    rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      LericoneSubst.apply_snocC_eq_apply_cTransform hτ .eps A,
      LericoneSubst.apply_snocC_eq_apply_cTransform hτ .eps B, Lrn.cTransform_eps] at himp
    exact .r2 (ihA σ) himp
  | r3 _ ih =>
    rename_i A B _
    let τ : LericoneSubst α β := fun z a ↦
      match z.dropTrailingC? with | some x => σ (x ++ .n .eps).snocC a | none => σ .eps a
    have hτ : ∀ (x : Lrn) (a : α), τ x.snocC a = σ (x ++ .n .eps).snocC a := fun x a ↦ by simp [τ]
    have himp := ih τ
    rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      LericoneSubst.apply_snocC_eq_apply_append_snocC (.n .eps) hτ .eps A,
      LericoneSubst.apply_snocC_eq_apply_append_snocC (.n .eps) hτ .eps B, Lrn.eps_append] at himp
    exact .r3 himp
  | r4 _ _ ihAB ihCD =>
    rename_i A B C D _ _
    let τL : LericoneSubst α β := fun z a ↦
      match z.dropTrailingC? with | some x => σ (x ++ .l .eps).snocC a | none => σ .eps a
    let τR : LericoneSubst α β := fun z a ↦
      match z.dropTrailingC? with | some x => σ (x ++ .r .eps).snocC a | none => σ .eps a
    have hτL : ∀ (x : Lrn) (a : α), τL x.snocC a = σ (x ++ .l .eps).snocC a :=
      fun x a ↦ by simp [τL]
    have hτR : ∀ (x : Lrn) (a : α), τR x.snocC a = σ (x ++ .r .eps).snocC a :=
      fun x a ↦ by simp [τR]
    have himpL := ihAB τL
    have himpR := ihCD τR
    rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      LericoneSubst.apply_snocC_eq_apply_append_snocC (.l .eps) hτL .eps A,
      LericoneSubst.apply_snocC_eq_apply_append_snocC (.l .eps) hτL .eps B, Lrn.eps_append] at himpL
    rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      LericoneSubst.apply_snocC_eq_apply_append_snocC (.r .eps) hτR .eps C,
      LericoneSubst.apply_snocC_eq_apply_append_snocC (.r .eps) hτR .eps D, Lrn.eps_append] at himpR
    exact .r4 himpL himpR

/-- If $\varphi$ is provable in $\mathbf{B}$, then for every faithful lericone substitution
$\sigma$, $\sigma(\varepsilon, \varphi)$ is provable in $\mathbf{B}$. -/
theorem bProvable_lericoneSubst_apply_eps {φ : RelevantFormula α} (h : BProvable φ)
    {σ : LericoneSubst α β} (hσ : σ.IsFaithful) : BProvable (σ.apply .eps φ) := by
  replace h := h.toBMinProvable
  induction h generalizing σ with
  | a1 A => exact .a1 (σ.apply .c A)
  | a2Left A B => exact .a2Left (σ.apply .c A) (σ.apply .c B)
  | a2Right A B => exact .a2Right (σ.apply .c A) (σ.apply .c B)
  | a3Left A B => exact .a3Left (σ.apply .c A) (σ.apply .c B)
  | a3Right A B => exact .a3Right (σ.apply .c A) (σ.apply .c B)
  | a4 A B C => exact .a4 (σ.apply .c A) (σ.apply .c B) (σ.apply .c C)
  | a5 A B C => exact .a5 (σ.apply (.l .c) A) (σ.apply (.r .c) B) (σ.apply (.r .c) C)
  | a6 A B C => exact .a6 (σ.apply (.l .c) A) (σ.apply (.l .c) B) (σ.apply (.r .c) C)
  | a9 A =>
    change BProvable ((σ.apply (.n (.n .c)) A).neg.neg.imp (σ.apply .c A))
    rw [hσ.apply_eq (FaithfulEquiv.n_n .c) A]
    exact .a9 (σ.apply .c A)
  | r1 _ _ ih₁ ih₂ => exact .r1 (ih₁ hσ) (ih₂ hσ)
  | r2 _ _ ihA ihAB =>
    rename_i A B _ _
    have himp := ihAB (LericoneSubst.isFaithful_faithfulCTransform σ)
    rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      hσ.apply_faithfulCTransform_snocC .eps A, hσ.apply_faithfulCTransform_snocC .eps B,
      Lrn.cTransform_eps] at himp
    exact .r2 (ihA hσ) himp
  | r4 _ _ ihAB ihCD =>
    rename_i A B C D _ _
    have himpL := ihAB (LericoneSubst.isFaithful_faithfulShift σ (.l .eps))
    have himpR := ihCD (LericoneSubst.isFaithful_faithfulShift σ (.r .eps))
    rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      hσ.apply_faithfulShift_snocC (.l .eps) .eps A,
      hσ.apply_faithfulShift_snocC (.l .eps) .eps B, Lrn.eps_append] at himpL
    rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      hσ.apply_faithfulShift_snocC (.r .eps) .eps C,
      hσ.apply_faithfulShift_snocC (.r .eps) .eps D, Lrn.eps_append] at himpR
    exact .r4 himpL himpR
  | r5 _ ih =>
    rename_i C D _
    have himp := ih (LericoneSubst.isFaithful_faithfulShift σ (.n .eps))
    rw [LericoneSubst.apply_imp_eps, LericoneSubst.apply_neg,
      show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
      hσ.apply_faithfulShift_snocC (.n .eps) .eps C, Lrn.eps_append,
      show LericoneSeq.n Lrn.eps.snocC = (Lrn.n .eps).snocC from rfl,
      hσ.apply_faithfulShift_snocC (.n .eps) (.n .eps) D,
      show (Lrn.n .eps ++ .n .eps).snocC = .n (.n .c) from rfl,
      hσ.apply_eq (FaithfulEquiv.n_n .c) D] at himp
    exact .r5 himp

end HilbertInvariance

/-! ### Lericone-Sensitive Assignments, Classical Lericone Validity (`CLV`), and Faithful `CLV~` -/

/-- A lericone-sensitive truth-value assignment $f : \mathsf{LRCN} \times \mathsf{At}_\alpha \to
\{0, 1\}$. -/
def LericoneAssign (α : Type u) : Type u := LericoneSeq → α → Bool

namespace LericoneAssign

section EvalAndFaithful

variable {α : Type u}

/-- `LericoneAssign α` is inhabited by the constant `false` assignment. -/
instance instInhabited : Inhabited (LericoneAssign α) := ⟨fun _ _ ↦ false⟩

/-- Extensionality of lericone-sensitive truth-value assignments. -/
@[ext] theorem ext {f₁ f₂ : LericoneAssign α} (h : ∀ x a, f₁ x a = f₂ x a) : f₁ = f₂ :=
  funext fun x ↦ funext (h x)

/-- Recursive truth-value evaluation $f(\overline{x}, A) \in \{0, 1\}$ extending a lericone
assignment $f$ to arbitrary formulas in `RelevantFormula α`. -/
def eval (f : LericoneAssign α) : LericoneSeq → RelevantFormula α → Bool
  | x, .var a => f x a
  | x, .and φ ψ => f.eval x φ && f.eval x ψ
  | x, .or φ ψ => f.eval x φ || f.eval x ψ
  | x, .neg φ => !(f.eval (.n x) φ)
  | x, .imp φ ψ =>
    if x = .eps then !(f.eval .c φ) || f.eval .c ψ
    else !(f.eval (.l x) φ) || f.eval (.r x) ψ

lemma eval_def (f : LericoneAssign α) (x : LericoneSeq) (φ : RelevantFormula α) :
    f.eval x φ = match φ with
      | .var a => f x a
      | .and ψ₁ ψ₂ => f.eval x ψ₁ && f.eval x ψ₂
      | .or ψ₁ ψ₂ => f.eval x ψ₁ || f.eval x ψ₂
      | .neg ψ => !(f.eval (.n x) ψ)
      | .imp ψ₁ ψ₂ =>
        if x = .eps then !(f.eval .c ψ₁) || f.eval .c ψ₂
        else !(f.eval (.l x) ψ₁) || f.eval (.r x) ψ₂ := by cases φ <;> rfl

@[simp, grind =] theorem eval_var (f : LericoneAssign α) (x : LericoneSeq) (a : α) :
    f.eval x (.var a) = f x a := rfl
@[simp, grind =] theorem eval_and (f : LericoneAssign α) (x : LericoneSeq)
    (φ ψ : RelevantFormula α) : f.eval x (.and φ ψ) = (f.eval x φ && f.eval x ψ) := rfl
@[simp, grind =] theorem eval_or (f : LericoneAssign α) (x : LericoneSeq)
    (φ ψ : RelevantFormula α) : f.eval x (.or φ ψ) = (f.eval x φ || f.eval x ψ) := rfl
@[simp, grind =] theorem eval_neg (f : LericoneAssign α) (x : LericoneSeq)
    (φ : RelevantFormula α) : f.eval x (.neg φ) = !(f.eval (.n x) φ) := rfl
@[simp, grind =] theorem eval_imp_eps (f : LericoneAssign α) (φ ψ : RelevantFormula α) :
    f.eval .eps (.imp φ ψ) = (!(f.eval .c φ) || f.eval .c ψ) := rfl

/-- Evaluation of `φ.imp ψ` at `x ≠ .eps` evaluates antecedent at `.l x` and consequent at
`.r x`. -/
theorem eval_imp_of_ne_eps (f : LericoneAssign α) {x : LericoneSeq} (hx : x ≠ .eps)
    (φ ψ : RelevantFormula α) :
    f.eval x (.imp φ ψ) = (!(f.eval (.l x) φ) || f.eval (.r x) ψ) := by rw [eval_def]; simp [hx]

/-- Evaluation of `φ.imp ψ` at `x.snocC` steps to `(Lrn.l x).snocC` and `(Lrn.r x).snocC`. -/
@[grind =] theorem eval_imp_snocC (f : LericoneAssign α) (x : Lrn) (φ ψ : RelevantFormula α) :
    f.eval x.snocC (.imp φ ψ) = (!(f.eval (Lrn.l x).snocC φ) || f.eval (Lrn.r x).snocC ψ) :=
  f.eval_imp_of_ne_eps (Lrn.snocC_ne_eps x) φ ψ

/-- Two assignments agreeing at `(lrcnFrom x occ, a)` for all atomic occurrences in `φ` evaluate
identically on `(x, φ)`. -/
theorem eval_congr {f₁ f₂ : LericoneAssign α} {x : LericoneSeq} {φ : RelevantFormula α}
    (h : ∀ {a : α} (occ : SubformulaOcc φ (.var a)),
      f₁ (lrcnFrom x occ) a = f₂ (lrcnFrom x occ) a) : f₁.eval x φ = f₂.eval x φ := by
  induction φ generalizing x with
  | var _ => exact h .here
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ Bool.and (ih₁ fun o ↦ h (.andLeft o)) (ih₂ fun o ↦ h (.andRight o))
  | or _ _ ih₁ ih₂ =>
    exact congrArg₂ Bool.or (ih₁ fun o ↦ h (.orLeft o)) (ih₂ fun o ↦ h (.orRight o))
  | neg _ ih => exact congrArg not (ih fun o ↦ h (.negSub o))
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx
      exact congrArg₂ (fun b₁ b₂ ↦ !b₁ || b₂)
        (ih₁ fun o ↦ h (.impLeft o)) (ih₂ fun o ↦ h (.impRight o))
    · rw [eval_imp_of_ne_eps f₁ hx, eval_imp_of_ne_eps f₂ hx]
      exact congrArg₂ (fun b₁ b₂ ↦ !b₁ || b₂)
        (ih₁ fun o ↦ by
          have ho := h (.impLeft o); rwa [lrcnFrom_impLeft_of_ne_eps hx] at ho)
        (ih₂ fun o ↦ by
          have ho := h (.impRight o); rwa [lrcnFrom_impRight_of_ne_eps hx] at ho)

/-- Sequence-independent lericone assignment lifted from a classical valuation `v : α → Bool`. -/
def ofClassical (v : α → Bool) : LericoneAssign α := fun _ a ↦ v a

lemma ofClassical_def (v : α → Bool) : ofClassical v = fun _ a ↦ v a := rfl

@[simp, grind =] theorem ofClassical_apply (v : α → Bool) (x : LericoneSeq) (a : α) :
    ofClassical v x a = v a := rfl

@[simp, grind =] theorem eval_ofClassical (v : α → Bool) (x : LericoneSeq)
    (φ : RelevantFormula α) : (ofClassical v).eval x φ = φ.evalBool v := by
  induction φ generalizing x with
  | var _ | and _ _ _ _ | or _ _ _ _ | neg _ _ => simp [*]
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; simp [ih₁, ih₂]
    · rw [eval_imp_of_ne_eps _ hx, evalBool_imp, ih₁, ih₂]

/-- Evaluating a formula substituted with `topB` where `f z a = true` and `botB` where
`f z a = false` under `v` reproduces `f.eval x φ`. -/
theorem evalBool_if_subst {β : Type v} (f : LericoneAssign α) (v : β → Bool)
    (topB botB : RelevantFormula β) (htop : topB.evalBool v = true)
    (hbot : botB.evalBool v = false) (x : LericoneSeq) (φ : RelevantFormula α) :
    ((LericoneSubst.apply (fun z a ↦ if f z a then topB else botB) x φ)).evalBool v =
      f.eval x φ := by
  let σ : LericoneSubst α β := fun z a ↦ if f z a then topB else botB
  change (σ.apply x φ).evalBool v = f.eval x φ
  induction φ generalizing x with
  | var a =>
    rw [LericoneSubst.apply_var, eval_var]; dsimp only [σ]
    cases f x a <;> simp [htop, hbot]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | neg _ ih₁ => simp [*]
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; simp [ih₁, ih₂]
    · rw [LericoneSubst.apply_imp_of_ne_eps σ hx, eval_imp_of_ne_eps f hx, evalBool_imp, ih₁, ih₂]

/-- Variant evaluation testing a $c$-free conditional guard interpreting $c\overline{x}$ as
$\overline{x}c = \mathrm{x.toLrn.snocC}$. -/
def evalCFreeVariant (f : LericoneAssign α) : LericoneSeq → RelevantFormula α → Bool
  | x, .var a => f x a
  | x, .and φ ψ => f.evalCFreeVariant x φ && f.evalCFreeVariant x ψ
  | x, .or φ ψ => f.evalCFreeVariant x φ || f.evalCFreeVariant x ψ
  | x, .neg φ => !(f.evalCFreeVariant (.n x) φ)
  | x, .imp φ ψ =>
    if x.isCFree then !(f.evalCFreeVariant x.toLrn.snocC φ) || f.evalCFreeVariant x.toLrn.snocC ψ
    else !(f.evalCFreeVariant (.l x) φ) || f.evalCFreeVariant (.r x) ψ

lemma evalCFreeVariant_def (f : LericoneAssign α) (x : LericoneSeq) (φ : RelevantFormula α) :
    f.evalCFreeVariant x φ = match φ with
      | .var a => f x a
      | .and ψ₁ ψ₂ => f.evalCFreeVariant x ψ₁ && f.evalCFreeVariant x ψ₂
      | .or ψ₁ ψ₂ => f.evalCFreeVariant x ψ₁ || f.evalCFreeVariant x ψ₂
      | .neg ψ => !(f.evalCFreeVariant (.n x) ψ)
      | .imp ψ₁ ψ₂ =>
        if x.isCFree then
          !(f.evalCFreeVariant x.toLrn.snocC ψ₁) || f.evalCFreeVariant x.toLrn.snocC ψ₂
        else
          !(f.evalCFreeVariant (.l x) ψ₁) || f.evalCFreeVariant (.r x) ψ₂ := by cases φ <;> rfl

/-- Sequent satisfaction $f \vDash X \Rightarrow A$: either $f(\varepsilon, B) = 0$ for some
$B \in X$ or $f(\varepsilon, A) = 1$. -/
def Satisfies (f : LericoneAssign α) (X : Set (RelevantFormula α))
    (A : RelevantFormula α) : Prop :=
  (∃ B ∈ X, f.eval .eps B = false) ∨ f.eval .eps A = true
lemma satisfies_def (f : LericoneAssign α) (X : Set (RelevantFormula α))
    (A : RelevantFormula α) :
    f.Satisfies X A = ((∃ B ∈ X, f.eval .eps B = false) ∨ f.eval .eps A = true) := rfl
theorem satisfies_iff {f : LericoneAssign α} {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    f.Satisfies X A ↔ (∃ B ∈ X, f.eval .eps B = false) ∨ f.eval .eps A = true := Iff.rfl

/-- Implicational characterization of `LericoneAssign.Satisfies`. -/
@[simp, grind =] theorem satisfies_iff_forall_eval_eq_true {f : LericoneAssign α}
    {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    f.Satisfies X A ↔ ((∀ B ∈ X, f.eval .eps B = true) → f.eval .eps A = true) := by
  rw [satisfies_def]
  refine ⟨fun h hX ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨B, hBX, hBf⟩ | hA
    · rw [hX B hBX] at hBf; cases hBf
    · exact hA
  · by_cases hX : ∀ B ∈ X, f.eval .eps B = true
    · exact Or.inr (h hX)
    · push Not at hX
      obtain ⟨B, hBX, hBne⟩ := hX
      exact Or.inl ⟨B, hBX, Bool.eq_false_iff.mpr hBne⟩

/-- A lericone assignment $f$ is *faithful* when $f(\overline{x}, \varphi) = f(\overline{y},
\varphi)$ for all formulas $\varphi$ whenever $\overline{x} \sim \overline{y}$. -/
def IsFaithful (f : LericoneAssign α) : Prop :=
  ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y → ∀ φ : RelevantFormula α, f.eval x φ = f.eval y φ
lemma isFaithful_def (f : LericoneAssign α) :
    f.IsFaithful = ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y →
      ∀ φ : RelevantFormula α, f.eval x φ = f.eval y φ := rfl
@[simp, grind =] theorem isFaithful_iff {f : LericoneAssign α} :
    f.IsFaithful ↔ ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y →
      ∀ φ : RelevantFormula α, f.eval x φ = f.eval y φ := Iff.rfl
theorem IsFaithful.eval_eq {f : LericoneAssign α} (hf : f.IsFaithful) {x y : LericoneSeq}
    (hxy : FaithfulEquiv x y) (φ : RelevantFormula α) : f.eval x φ = f.eval y φ := hf hxy φ
theorem IsFaithful.var_eq {f : LericoneAssign α} (hf : f.IsFaithful) {x y : LericoneSeq}
    (hxy : FaithfulEquiv x y) (a : α) : f x a = f y a := hf hxy (.var a)
theorem isFaithful_ofClassical (v : α → Bool) : (ofClassical v).IsFaithful :=
  fun _ _ _ _ ↦ by simp

/-- Any lericone assignment invariant under `LericoneSeq.faithfulNorm` on atoms is faithful across
all formulas. -/
theorem isFaithful_of_eq_faithfulNorm {f : LericoneAssign α}
    (h : ∀ (z : LericoneSeq) (a : α), f z a = f z.faithfulNorm a) : f.IsFaithful := by
  let topP : RelevantFormula PUnit.{u + 1} := .imp (.var .unit) (.var .unit)
  let σ : LericoneSubst α PUnit.{u + 1} := fun z a ↦ if f z a then topP else .neg topP
  have hσ : σ.IsFaithful := LericoneSubst.isFaithful_iff_eq_faithfulNorm.mpr fun z a ↦ by
    simp only [σ, h z a]
  intro x y hxy φ
  rw [← evalBool_if_subst f (fun _ ↦ true) topP (.neg topP) rfl rfl x φ,
    ← evalBool_if_subst f (fun _ ↦ true) topP (.neg topP) rfl rfl y φ]
  exact congrArg (evalBool (fun _ ↦ true)) (hσ.apply_eq hxy φ)

/-- Canonical normalization of a lericone assignment along `LericoneSeq.faithfulNorm`. -/
def faithfulNormalize (f : LericoneAssign α) : LericoneAssign α :=
  fun z a ↦ f z.faithfulNorm a
lemma faithfulNormalize_def (f : LericoneAssign α) :
    f.faithfulNormalize = fun z a ↦ f z.faithfulNorm a := rfl
@[simp, grind =] theorem faithfulNormalize_apply (f : LericoneAssign α) (z : LericoneSeq) (a : α) :
    f.faithfulNormalize z a = f z.faithfulNorm a := rfl
theorem isFaithful_faithfulNormalize (f : LericoneAssign α) : f.faithfulNormalize.IsFaithful :=
  isFaithful_of_eq_faithfulNorm fun _ _ ↦ by simp [LericoneSeq.faithfulNorm_faithfulNorm]

/-- Evaluating `f.faithfulNormalize` at any sequence `z` agrees with evaluating
`f.faithfulNormalize` at `z.faithfulNorm` across all formulas. -/
theorem eval_faithfulNormalize_eq_faithfulNorm (f : LericoneAssign α) (z : LericoneSeq)
    (φ : RelevantFormula α) :
    f.faithfulNormalize.eval z φ = f.faithfulNormalize.eval z.faithfulNorm φ := by
  induction φ generalizing z with
  | var _ => simp [LericoneSeq.faithfulNorm_faithfulNorm]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih =>
    rw [eval_neg, eval_neg, ih (.n z), ih (.n z.faithfulNorm),
      LericoneSeq.faithfulNorm_n_faithfulNorm]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    by_cases hz : z.faithfulNorm = .eps
    · rw [hz]
      exact (isFaithful_faithfulNormalize f).eval_eq
        (LericoneSeq.faithfulNorm_eq_eps_iff.mp hz) (.imp ψ₁ ψ₂)
    · have hz0 : z ≠ .eps := fun h ↦ hz (by simp [h])
      rw [eval_imp_of_ne_eps _ hz0, eval_imp_of_ne_eps _ hz, ih₁ (.l z), ih₂ (.r z),
        LericoneSeq.faithfulNorm_l_of_ne_eps hz, LericoneSeq.faithfulNorm_r_of_ne_eps hz]
/-- When `f` is faithful, `f.faithfulNormalize.eval z φ` equals `f.eval z.faithfulNorm φ` for all
sequences `z` and formulas `φ`. -/
theorem IsFaithful.eval_faithfulNormalize {f : LericoneAssign α} (hf : f.IsFaithful)
    (z : LericoneSeq) (φ : RelevantFormula α) :
    f.faithfulNormalize.eval z φ = f.eval z.faithfulNorm φ := by
  induction φ generalizing z with
  | var _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg B ih =>
    rw [eval_neg, eval_neg, ih (.n z)]; congr 1
    rcases LericoneSeq.eq_toLericoneSeq_or_eq_snocC z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [show LericoneSeq.n u.toLericoneSeq = (Lrn.n u).toLericoneSeq from rfl,
        LericoneSeq.faithfulNorm_toLericoneSeq, LericoneSeq.faithfulNorm_toLericoneSeq,
        Lrn.faithfulReduct_n]
      cases u.faithfulReduct with
      | eps | l _ | r _ => rfl
      | n w => rw [Lrn.cTransform_n]; exact hf.eval_eq (FaithfulEquiv.n_n w.cTransform).symm B
    · rw [show LericoneSeq.n u.snocC = (Lrn.n u).snocC from rfl,
        LericoneSeq.faithfulNorm_snocC, LericoneSeq.faithfulNorm_snocC]
      have heq : Lrn.FaithfulEquiv (Lrn.n u).faithfulReduct (Lrn.n u.faithfulReduct) :=
        (Lrn.n u).faithfulEquiv_faithfulReduct.symm.trans
          (Lrn.faithfulEquiv_iff_toLericoneSeq.mpr
            (Lrn.faithfulEquiv_iff_toLericoneSeq.mp u.faithfulEquiv_faithfulReduct).n)
      exact hf.eval_eq (Lrn.faithfulEquiv_iff_snocC.mp heq) B
  | imp B C ih₁ ih₂ =>
    rcases LericoneSeq.eq_toLericoneSeq_or_eq_snocC z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [LericoneSeq.faithfulNorm_toLericoneSeq]
      by_cases hu : u.faithfulReduct = .eps
      · rw [hu, Lrn.cTransform_eps, eval_imp_eps]
        have hl : (LericoneSeq.l u.toLericoneSeq).faithfulNorm = .c := by
          rw [show LericoneSeq.l u.toLericoneSeq = (Lrn.l u).toLericoneSeq from rfl,
            LericoneSeq.faithfulNorm_toLericoneSeq, Lrn.faithfulReduct_l, hu]; rfl
        have hr : (LericoneSeq.r u.toLericoneSeq).faithfulNorm = .c := by
          rw [show LericoneSeq.r u.toLericoneSeq = (Lrn.r u).toLericoneSeq from rfl,
            LericoneSeq.faithfulNorm_toLericoneSeq, Lrn.faithfulReduct_r, hu]; rfl
        by_cases hue : u = .eps
        · subst hue; simp [ih₁ .c, ih₂ .c]
        · rw [eval_imp_of_ne_eps _ (mt Lrn.toLericoneSeq_eq_eps_iff.mp hue), ih₁, ih₂, hl, hr]
      · have hue : u ≠ .eps := fun h ↦ hu (by simp [h])
        have hl : (LericoneSeq.l u.toLericoneSeq).faithfulNorm =
            .l u.faithfulReduct.cTransform := by
          rw [show LericoneSeq.l u.toLericoneSeq = (Lrn.l u).toLericoneSeq from rfl,
            LericoneSeq.faithfulNorm_toLericoneSeq, Lrn.faithfulReduct_l, Lrn.cTransform_l]
          simp [hu]
        have hr : (LericoneSeq.r u.toLericoneSeq).faithfulNorm =
            .r u.faithfulReduct.cTransform := by
          rw [show LericoneSeq.r u.toLericoneSeq = (Lrn.r u).toLericoneSeq from rfl,
            LericoneSeq.faithfulNorm_toLericoneSeq, Lrn.faithfulReduct_r, Lrn.cTransform_r]
          simp [hu]
        rw [eval_imp_of_ne_eps _ (mt Lrn.toLericoneSeq_eq_eps_iff.mp hue),
          eval_imp_of_ne_eps _ (mt Lrn.cTransform_eq_eps_iff.mp hu), ih₁, ih₂, hl, hr]
    · rw [LericoneSeq.faithfulNorm_snocC, eval_imp_snocC, eval_imp_snocC, ih₁, ih₂,
        LericoneSeq.faithfulNorm_snocC, LericoneSeq.faithfulNorm_snocC,
        Lrn.faithfulReduct_l, Lrn.faithfulReduct_r]

/-- Every faithful assignment agrees with `faithfulNormalize` at `.eps` across all formulas. -/
theorem IsFaithful.eval_faithfulNormalize_eps {f : LericoneAssign α} (hf : f.IsFaithful)
    (φ : RelevantFormula α) : f.faithfulNormalize.eval .eps φ = f.eval .eps φ :=
  hf.eval_faithfulNormalize .eps φ

/-- Over any nonempty variable carrier `α`, there exists a faithful assignment `f` with
`f (.l .eps) a ≠ f (.l .eps).faithfulNorm a` (constructed from polarity `z.toLrn.isPos`). -/
theorem exists_isFaithful_ne_faithfulNorm [Nonempty α] :
    ∃ (f : LericoneAssign α) (z : LericoneSeq) (a : α),
      f.IsFaithful ∧ f z a ≠ f z.faithfulNorm a := by
  let ⟨a₀⟩ := ‹Nonempty α›
  let f₀ : LericoneAssign α := fun z _ ↦ z.toLrn.isPos
  have heval : ∀ (z : LericoneSeq) (φ : RelevantFormula α), f₀.eval z φ = z.toLrn.isPos := by
    intro z φ; induction φ generalizing z with
    | var _ => rfl
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | neg _ ih => simp [ih (.n z)]
    | imp _ _ ih₁ ih₂ =>
      by_cases hz : z = .eps
      · subst hz; simp [ih₁ .c, ih₂ .c]
      · rw [eval_imp_of_ne_eps _ hz, ih₁ (.l z), ih₂ (.r z)]; simp
  have hf₀ : f₀.IsFaithful := by
    intro x y hxy φ; rw [heval x φ, heval y φ]
    rcases LericoneSeq.eq_toLericoneSeq_or_eq_snocC x with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases LericoneSeq.eq_toLericoneSeq_or_eq_snocC y with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · simpa using (Lrn.faithfulEquiv_iff_toLericoneSeq.mpr hxy).isPos_eq
    · have hc := hxy.isCFree_eq; simp at hc
    · have hc := hxy.isCFree_eq; simp at hc
    · simpa using (Lrn.faithfulEquiv_iff_snocC.mpr hxy).isPos_eq
  refine ⟨f₀, .l .eps, a₀, hf₀, ?_⟩
  have hnorm : (LericoneSeq.l .eps).faithfulNorm = .c :=
    LericoneSeq.faithfulNorm_toLericoneSeq (.l .eps)
  rw [hnorm]; decide

end EvalAndFaithful
end LericoneAssign

section ConsequenceAndLogics
variable {α : Type u}

/-- Classical lericone semantic entailment $X \vDash_{\mathsf{LRCN}} A$. -/
def LericoneEntails (X : Set (RelevantFormula α)) (A : RelevantFormula α) : Prop :=
  ∀ f : LericoneAssign α, f.Satisfies X A
lemma lericoneEntails_def (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    LericoneEntails X A = ∀ f : LericoneAssign α, f.Satisfies X A := rfl
theorem lericoneEntails_iff {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    LericoneEntails X A ↔ ∀ f : LericoneAssign α, f.Satisfies X A := Iff.rfl

/-- Monotonicity of `LericoneEntails` in the premise set. -/
theorem lericoneEntails_mono {X₁ X₂ : Set (RelevantFormula α)} (hsub : X₁ ⊆ X₂)
    {A : RelevantFormula α} (h : LericoneEntails X₁ A) : LericoneEntails X₂ A := fun f ↦ by
  rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]
  exact fun hX₂ ↦ (LericoneAssign.satisfies_iff_forall_eval_eq_true.mp (h f))
    fun B hB ↦ hX₂ B (hsub hB)

/-- Classical lericone validity $\emptyset \vDash_{\mathsf{LRCN}} A$. -/
def IsClassicallyLericoneValid (A : RelevantFormula α) : Prop := LericoneEntails ∅ A
lemma isClassicallyLericoneValid_def (A : RelevantFormula α) :
    IsClassicallyLericoneValid A = LericoneEntails ∅ A := rfl
@[simp, grind =] theorem isClassicallyLericoneValid_iff_eval {A : RelevantFormula α} :
    IsClassicallyLericoneValid A ↔ ∀ f : LericoneAssign α, f.eval .eps A = true := by
  simp [isClassicallyLericoneValid_def, lericoneEntails_def]
/-- Classical lericone invariant logic $\mathbf{CLV}(\alpha)$. -/
def clvLogic (α : Type u) : Set (RelevantFormula α) := {A | IsClassicallyLericoneValid A}
lemma clvLogic_def (α : Type u) : clvLogic α = {A | IsClassicallyLericoneValid A} := rfl
@[simp, grind =] theorem mem_clvLogic_iff {A : RelevantFormula α} :
    A ∈ clvLogic α ↔ IsClassicallyLericoneValid A := Iff.rfl

/-- Faithful lericone semantic entailment $X \vDash_{\mathsf{LRCN}^\sim} A$. -/
def FaithfulLericoneEntails (X : Set (RelevantFormula α)) (A : RelevantFormula α) : Prop :=
  ∀ f : LericoneAssign α, f.IsFaithful → f.Satisfies X A
lemma faithfulLericoneEntails_def (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    FaithfulLericoneEntails X A = ∀ f : LericoneAssign α, f.IsFaithful → f.Satisfies X A := rfl
theorem faithfulLericoneEntails_iff {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    FaithfulLericoneEntails X A ↔ ∀ f : LericoneAssign α, f.IsFaithful → f.Satisfies X A := Iff.rfl

/-- `FaithfulLericoneEntails X A` is equivalent to satisfaction under all assignments invariant
under `LericoneSeq.faithfulNorm` on atoms. -/
theorem faithfulLericoneEntails_iff_eq_faithfulNorm {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    FaithfulLericoneEntails X A ↔ ∀ f : LericoneAssign α,
      (∀ (z : LericoneSeq) (a : α), f z a = f z.faithfulNorm a) → f.Satisfies X A := by
  refine ⟨fun h f hnorm ↦ h f (LericoneAssign.isFaithful_of_eq_faithfulNorm hnorm),
    fun h f hf ↦ ?_⟩
  have hsat := h f.faithfulNormalize fun _ _ ↦ by simp [LericoneSeq.faithfulNorm_faithfulNorm]
  rw [LericoneAssign.satisfies_iff_forall_eval_eq_true] at hsat ⊢
  intro hX; rw [← hf.eval_faithfulNormalize_eps A]
  exact hsat fun B hBX ↦ by rw [hf.eval_faithfulNormalize_eps B]; exact hX B hBX

/-- Faithful lericone validity $\emptyset \vDash_{\mathsf{LRCN}^\sim} A$. -/
def IsFaithfullyLericoneValid (A : RelevantFormula α) : Prop := FaithfulLericoneEntails ∅ A
lemma isFaithfullyLericoneValid_def (A : RelevantFormula α) :
    IsFaithfullyLericoneValid A = FaithfulLericoneEntails ∅ A := rfl
@[simp, grind =] theorem isFaithfullyLericoneValid_iff_eval {A : RelevantFormula α} :
    IsFaithfullyLericoneValid A ↔
      ∀ f : LericoneAssign α, f.IsFaithful → f.eval .eps A = true := by
  simp [isFaithfullyLericoneValid_def, faithfulLericoneEntails_def]
/-- Faithful classical lericone invariant logic $\mathbf{CLV}^\sim(\alpha)$. -/
def clvSimLogic (α : Type u) : Set (RelevantFormula α) := {A | IsFaithfullyLericoneValid A}
lemma clvSimLogic_def (α : Type u) : clvSimLogic α = {A | IsFaithfullyLericoneValid A} := rfl
@[simp, grind =] theorem mem_clvSimLogic_iff {A : RelevantFormula α} :
    A ∈ clvSimLogic α ↔ IsFaithfullyLericoneValid A := Iff.rfl
end ConsequenceAndLogics
end Papers.arxiv_2409_08942
