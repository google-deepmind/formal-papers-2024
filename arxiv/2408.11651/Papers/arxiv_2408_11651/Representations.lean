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

public import Papers.arxiv_2408_11651.Prerequisites.Logic.Modal.PropBasis
import Mathlib.Tactic.FinCases

/-!
# Propositional Single-Occurrence Coordinate Representations Across Boolean Bases

Single-occurrence propositional coordinate representations (`PL[G]`-representations of `(f, i)`),
characterization over `deMorganBasis` and `extDeMorganBasis` via local monotonicity, and
Pelletier–Martin synthesis of `deMorganBasis` and `extDeMorganBasis` in complete bases containing
`⊤` and `⊥`, formalized under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2408_11651.semFun_eq_of_equiv`, `verum_equiv_disj_neg_and_nullary_witness`
* `Papers.arxiv_2408_11651.IsPLRepresentationAt`, `HasCoordRepresentation`,
  `HasOpRepresentations`, `HasRepresentations`, `hasCoordRepresentation_of_exists`
* `Papers.arxiv_2408_11651.hasRepresentations_maj_conj_disj`,
  `not_hasOpRepresentations_biimp_deMorganBasis`, `not_hasRepresentations_biimp_neg_conj_disj`
* `Papers.arxiv_2408_11651.not_equiv_paper_boole_shannon_display`,
  `equiv_repaired_boole_shannon_display`, `hasOpRepresentations_extDeMorganBasis`,
  `hasOpRepresentations_deMorganBasis_iff_isLocallyMonotone`
* `Papers.arxiv_2408_11651.hasOpRepresentations_neg`, `hasOpRepresentations_disj`,
  `hasOpRepresentations_conj`, `hasOpRepresentations_biimp`,
  `hasRepresentations_deMorganBasis_of_isComplete`,
  `hasRepresentations_extDeMorganBasis_of_isComplete`

## Source correspondence
* `final.tex` (`arXiv:2408.11651v4`): Example 2.1 (`\label{ex:a}`,
  383–394), Definition 3.4 (`\label{def:representation}`, 659–671), Example 3.5
  (`\label{E:representations}`, 673–697), Proposition 3.11
  (`\label{thm:mon-iff-reduce-to-ems@prop}`, 1192–1284), Theorem 3.12
  (`\label{T:PL[G]-representations-of-extDM}`, 1295–1309), and Propositions 3.13–3.15
  (`\label{P-generate-negation}`, 1391–1672).

## Formalization Notes
* In Proposition 3.11(1) (`final.tex`, lines 1220–1221, `arXiv:2408.11651v4`), the displayed
  rewrite `(α ∧ β) ∨ (¬(α ∧ β) ∧ (p_k ↔ (α ∧ ¬β)))` evaluates to `true` rather than `false` when
  `α = ⊥`, `β = ⊥`, and `I(p_k) = false` (`not_equiv_paper_boole_shannon_display`); replacing
  `¬(α ∧ β)` by `α ∨ β` yields an equivalent single-occurrence formula
  (`equiv_repaired_boole_shannon_display`).
-/

@[expose] public section
universe u
namespace Papers.arxiv_2408_11651
open BooleanOp

/-! ### Induced Truth Functions and Supporting Variable Tuples -/

/-- Equivalent formulas supported by an injective `y : Fin n → V` induce equal `semFun`. -/
theorem semFun_eq_of_equiv {V : Type u} {F₁ F₂ : Set BooleanOp} {n : ℕ}
    {φ : PropBasisFormula F₁ V} {ψ : PropBasisFormula F₂ V} {y : Fin n → V}
    (hy : Function.Injective y) (hφ : φ.vars ⊆ Set.range y) (hψ : ψ.vars ⊆ Set.range y)
    (heq : PropBasisFormula.Equiv φ ψ) : φ.semFun y = ψ.semFun y :=
  (PropBasisFormula.semFun_eq_iff_equiv hy hφ hψ).mpr heq
/-- Over `deMorganBasis`, `⊤` and `x ∨ ¬x` are logically equivalent and induce equal unary truth
functions on `(fun _ : Fin 1 ↦ x)`, while `Fin.elim0` supports `⊤` but not `x ∨ ¬x`. -/
theorem verum_equiv_disj_neg_and_nullary_witness {V : Type u} (x : V) :
    let φ : PropBasisFormula deMorganBasis V := .verum verum_mem_deMorganBasis
    let ψ : PropBasisFormula deMorganBasis V :=
      (PropBasisFormula.var x).disj disj_mem_deMorganBasis
        ((PropBasisFormula.var x).neg neg_mem_deMorganBasis)
    PropBasisFormula.Equiv φ ψ ∧ φ.semFun (fun _ : Fin 1 ↦ x) = ψ.semFun (fun _ : Fin 1 ↦ x) ∧
      φ.vars ⊆ Set.range (Fin.elim0 : Fin 0 → V) ∧
      ¬ ψ.vars ⊆ Set.range (Fin.elim0 : Fin 0 → V) := by
  intro φ ψ; have heq : PropBasisFormula.Equiv φ ψ := PropBasisFormula.equiv_iff.mpr fun I ↦ by
    simp only [φ, ψ, PropBasisFormula.eval_verum, PropBasisFormula.eval_disj,
      PropBasisFormula.eval_var, PropBasisFormula.eval_neg]; cases I x <;> rfl
  exact ⟨heq, semFun_eq_of_equiv (Function.injective_of_subsingleton _) (by simp [φ])
    (fun q hq ↦ ⟨0, by simp [ψ] at hq; exact hq.symm⟩) heq,
    by simp [φ], fun hsub ↦ Fin.elim0 (hsub (show x ∈ ψ.vars by simp [ψ])).choose⟩

/-! ### Single-Occurrence Coordinate and Basis Representations -/

/-- A `PL[G]`-formula `ω` represents `(f, i)` on injective `p` with at most one `p i` leaf. -/
def IsPLRepresentationAt {V : Type u} (G : Set BooleanOp) (f : BooleanOp) (i : Fin f.arity)
    (p : Fin f.arity → V) (ω : PropBasisFormula G V) : Prop :=
  Function.Injective p ∧ ω.vars ⊆ Set.range p ∧ ω.semFun p = f.toFun ∧ ω.varCount (p i) ≤ 1
lemma isPLRepresentationAt_def {V : Type u} (G : Set BooleanOp) (f : BooleanOp) (i : Fin f.arity)
    (p : Fin f.arity → V) (ω : PropBasisFormula G V) : IsPLRepresentationAt G f i p ω =
      (Function.Injective p ∧ ω.vars ⊆ Set.range p ∧ ω.semFun p = f.toFun ∧
        ω.varCount (p i) ≤ 1) := rfl
@[simp, grind =] theorem isPLRepresentationAt_iff {V : Type u} {G : Set BooleanOp} {f : BooleanOp}
    {i : Fin f.arity} {p : Fin f.arity → V} {ω : PropBasisFormula G V} :
    IsPLRepresentationAt G f i p ω ↔ Function.Injective p ∧ ω.vars ⊆ Set.range p ∧
      ω.semFun p = f.toFun ∧ ω.varCount (p i) ≤ 1 := Iff.rfl
/-- Evaluating a `PL[G]`-representation `ω` of `(f, i)` on `p` under `I` equals `f (I ∘ p)`. -/
theorem IsPLRepresentationAt.eval_eq {V : Type u} {G : Set BooleanOp} {f : BooleanOp}
    {i : Fin f.arity} {p : Fin f.arity → V} {ω : PropBasisFormula G V}
    (h : IsPLRepresentationAt G f i p ω) (I : V → Bool) : ω.eval I = f (I ∘ p) :=
  h.2.2.1 ▸ PropBasisFormula.eval_eq_semFun h.1 h.2.1 I
/-- Characterization of `IsPLRepresentationAt` via logical equivalence with `opTuple f _ p`. -/
theorem isPLRepresentationAt_iff_equiv_opTuple {V : Type u} {G : Set BooleanOp} {f : BooleanOp}
    {i : Fin f.arity} {p : Fin f.arity → V} {ω : PropBasisFormula G V} :
    IsPLRepresentationAt G f i p ω ↔ Function.Injective p ∧ ω.vars ⊆ Set.range p ∧
      PropBasisFormula.Equiv ω (PropBasisFormula.opTuple f (Set.mem_singleton f) p) ∧
      ω.varCount (p i) ≤ 1 := by
  rw [isPLRepresentationAt_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun hvars ↦ and_congr_left fun _ ↦ ?_
  rw [← show (PropBasisFormula.opTuple f (Set.mem_singleton f) p).semFun p = f.toFun from
    funext fun a ↦ congrArg f.toFun (funext (PropBasisFormula.tupleVal_apply hp a))]
  exact PropBasisFormula.semFun_eq_iff_equiv hp hvars (by simp [PropBasisFormula.vars_opTuple])
/-- Every injective tuple `p : Fin f.arity → V` admits a `PL[G]`-representation of `(f, i)`. -/
def HasCoordRepresentation (V : Type u) (G : Set BooleanOp) (f : BooleanOp)
    (i : Fin f.arity) : Prop :=
  ∀ p : Fin f.arity → V, Function.Injective p →
    ∃ ω : PropBasisFormula G V, IsPLRepresentationAt G f i p ω
lemma hasCoordRepresentation_def (V : Type u) (G : Set BooleanOp) (f : BooleanOp)
    (i : Fin f.arity) : HasCoordRepresentation V G f i = (∀ p : Fin f.arity → V,
      Function.Injective p → ∃ ω : PropBasisFormula G V, IsPLRepresentationAt G f i p ω) := rfl
@[simp, grind =] theorem hasCoordRepresentation_iff {V : Type u} {G : Set BooleanOp}
    {f : BooleanOp} {i : Fin f.arity} : HasCoordRepresentation V G f i ↔ ∀ p : Fin f.arity → V,
      Function.Injective p → ∃ ω : PropBasisFormula G V, IsPLRepresentationAt G f i p ω := Iff.rfl
/-- A `PL[G]`-representation on one injective tuple extends to all injective tuples via
`mapVar`. -/
theorem hasCoordRepresentation_of_exists {V : Type u} {G : Set BooleanOp} {f : BooleanOp}
    {i : Fin f.arity} {p₀ : Fin f.arity → V} {ω₀ : PropBasisFormula G V}
    (h₀ : IsPLRepresentationAt G f i p₀ ω₀) : HasCoordRepresentation V G f i := by
  classical
  rcases h₀ with ⟨hp₀, hvars₀, hsem₀, hcnt₀⟩
  let ωFin := ω₀.mapVar (fun q ↦ if h : ∃ j, p₀ j = q then h.choose else i)
  have hback : ωFin.mapVar p₀ = ω₀ := by
    rw [PropBasisFormula.mapVar_comp]
    refine (PropBasisFormula.mapVar_congr fun q hq ↦ ?_).trans (PropBasisFormula.mapVar_id ω₀)
    obtain ⟨j, rfl⟩ := hvars₀ hq; simp only [Function.comp_apply, id_eq]
    split_ifs with hex <;> [exact hex.choose_spec; exact absurd ⟨j, rfl⟩ hex]
  intro p hp; refine ⟨ωFin.mapVar p, hp, ?_, funext fun a ↦ ?_, ?_⟩
  · rw [PropBasisFormula.vars_mapVar]; exact Set.image_subset_range p ωFin.vars
  · have hc : PropBasisFormula.tupleVal p a ∘ p = a :=
      funext (PropBasisFormula.tupleVal_apply hp a)
    have hc₀ : PropBasisFormula.tupleVal p₀ a ∘ p₀ = a :=
      funext (PropBasisFormula.tupleVal_apply hp₀ a)
    rw [PropBasisFormula.semFun_apply, PropBasisFormula.eval_mapVar, hc,
      ← show (ωFin.mapVar p₀).semFun p₀ a = ωFin.eval a by
        rw [PropBasisFormula.semFun_apply, PropBasisFormula.eval_mapVar, hc₀], hback, hsem₀]
  · rw [PropBasisFormula.varCount_mapVar_of_injective hp i ωFin]
    exact (PropBasisFormula.varCount_mapVar_of_injective hp₀ i ωFin).symm.le.trans
      (by rw [hback]; exact hcnt₀)
/-- Every coordinate `i : Fin f.arity` of `f` admits `PL[G]`-representations over `V`. -/
def HasOpRepresentations (V : Type u) (G : Set BooleanOp) (f : BooleanOp) : Prop :=
  ∀ i : Fin f.arity, HasCoordRepresentation V G f i
lemma hasOpRepresentations_def (V : Type u) (G : Set BooleanOp) (f : BooleanOp) :
    HasOpRepresentations V G f = ∀ i : Fin f.arity, HasCoordRepresentation V G f i := rfl
@[simp, grind =] theorem hasOpRepresentations_iff {V : Type u} {G : Set BooleanOp}
    {f : BooleanOp} :
    HasOpRepresentations V G f ↔ ∀ i : Fin f.arity, HasCoordRepresentation V G f i := Iff.rfl
/-- Every positive-arity operation `f ∈ F` admits `PL[G]`-representations over `V`. -/
def HasRepresentations (V : Type u) (F G : Set BooleanOp) : Prop :=
  ∀ f ∈ F, 0 < f.arity → HasOpRepresentations V G f
lemma hasRepresentations_def (V : Type u) (F G : Set BooleanOp) :
    HasRepresentations V F G = ∀ f ∈ F, 0 < f.arity → HasOpRepresentations V G f := rfl
@[simp, grind =] theorem hasRepresentations_iff {V : Type u} {F G : Set BooleanOp} :
    HasRepresentations V F G ↔ ∀ f ∈ F, 0 < f.arity → HasOpRepresentations V G f := Iff.rfl
/-- Monotonicity of `IsPLRepresentationAt` under basis inclusion `G₁ ⊆ G₂`. -/
theorem IsPLRepresentationAt.mono {V : Type u} {G₁ G₂ : Set BooleanOp} {f : BooleanOp}
    {i : Fin f.arity} {p : Fin f.arity → V} {ω : PropBasisFormula G₁ V} (hG : G₁ ⊆ G₂)
    (h : IsPLRepresentationAt G₁ f i p ω) : IsPLRepresentationAt G₂ f i p (ω.castLE hG) :=
  ⟨h.1, by simpa using h.2.1,
    by rw [← h.2.2.1]; ext a; simp [PropBasisFormula.semFun_apply], by simpa using h.2.2.2⟩
/-- Monotonicity of `HasCoordRepresentation` under basis inclusion `G₁ ⊆ G₂`. -/
theorem HasCoordRepresentation.mono {V : Type u} {G₁ G₂ : Set BooleanOp} {f : BooleanOp}
    {i : Fin f.arity} (hG : G₁ ⊆ G₂) (h : HasCoordRepresentation V G₁ f i) :
    HasCoordRepresentation V G₂ f i := fun p hp ↦ let ⟨ω, hω⟩ := h p hp; ⟨ω.castLE hG, hω.mono hG⟩
/-- Monotonicity of `HasOpRepresentations` under basis inclusion `G₁ ⊆ G₂`. -/
theorem HasOpRepresentations.mono {V : Type u} {G₁ G₂ : Set BooleanOp} {f : BooleanOp}
    (hG : G₁ ⊆ G₂) (h : HasOpRepresentations V G₁ f) : HasOpRepresentations V G₂ f :=
  fun i ↦ (h i).mono hG
/-- Contravariance of `HasRepresentations` in the source basis `F₁ ⊆ F₂`. -/
theorem HasRepresentations.mono_left {V : Type u} {F₁ F₂ G : Set BooleanOp} (hF : F₁ ⊆ F₂)
    (h : HasRepresentations V F₂ G) : HasRepresentations V F₁ G := fun f hf hp ↦ h f (hF hf) hp
/-- Covariance of `HasRepresentations` in the target basis `G₁ ⊆ G₂`. -/
theorem HasRepresentations.mono_right {V : Type u} {F G₁ G₂ : Set BooleanOp} (hG : G₁ ⊆ G₂)
    (h : HasRepresentations V F G₁) : HasRepresentations V F G₂ :=
  fun f hf hp ↦ (h f hf hp).mono hG
/-- Restricting a source basis `F` to `F \ G` preserves `HasRepresentations`. -/
theorem HasRepresentations.diff {V : Type u} {F G : Set BooleanOp}
    (h : HasRepresentations V F G) : HasRepresentations V (F \ G) G :=
  h.mono_left Set.sdiff_subset
private lemma hasCoordRepresentation_of_perm {V : Type u} {G : Set BooleanOp} {f : BooleanOp}
    {i₀ : Fin f.arity} (σ : Equiv.Perm (Fin f.arity))
    (hfσ : ∀ a : Fin f.arity → Bool, f (a ∘ σ) = f a)
    (h₀ : HasCoordRepresentation V G f i₀) : HasCoordRepresentation V G f (σ i₀) := by
  intro p hp; obtain ⟨ω, -, hvars, hsem, hcnt⟩ := h₀ (p ∘ σ) (hp.comp σ.injective)
  refine ⟨ω, hp, hvars.trans fun _ ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, funext fun a ↦ ?_, hcnt⟩
  rw [PropBasisFormula.semFun_apply, PropBasisFormula.eval_eq_semFun (hp.comp σ.injective) hvars,
    hsem, show PropBasisFormula.tupleVal p a ∘ (p ∘ σ) = a ∘ σ from
      funext fun j ↦ PropBasisFormula.tupleVal_apply hp a (σ j), hfσ]
private lemma hasCoordRepresentation_mk_two_symm {V : Type u} {G : Set BooleanOp}
    {fn : (Fin 2 → Bool) → Bool} (hfn : ∀ a : Fin 2 → Bool, fn (a ∘ Equiv.swap 0 1) = fn a)
    (h0 : HasCoordRepresentation V G (BooleanOp.mk 2 fn) 0) :
    HasCoordRepresentation V G (BooleanOp.mk 2 fn) 1 :=
  Equiv.swap_apply_left (0 : Fin 2) 1 ▸ hasCoordRepresentation_of_perm (Equiv.swap 0 1) hfn h0

/-! ### Local Monotonicity of Single-Occurrence De Morgan Formulas and Examples -/

private abbrev EvalMonoAt {V : Type u} [DecidableEq V] (q : V)
    (ω : PropBasisFormula deMorganBasis V) : Prop :=
  (∀ I, ω.eval (Function.update I q false) ≤ ω.eval (Function.update I q true)) ∨
  (∀ I, ω.eval (Function.update I q true) ≤ ω.eval (Function.update I q false))
private lemma binary_mono_step {V : Type u} [DecidableEq V] (op : Bool → Bool → Bool)
    (hop : ∀ x₁ x₂ y₁ y₂ : Bool, x₁ ≤ x₂ → y₁ ≤ y₂ → op x₁ y₁ ≤ op x₂ y₂) (q : V)
    (α β : PropBasisFormula deMorganBasis V) (hsum : α.varCount q + β.varCount q ≤ 1)
    (ihα : α.varCount q ≤ 1 → EvalMonoAt q α) (ihβ : β.varCount q ≤ 1 → EvalMonoAt q β) :
    (∀ I, op (α.eval (Function.update I q false)) (β.eval (Function.update I q false)) ≤
      op (α.eval (Function.update I q true)) (β.eval (Function.update I q true))) ∨
    (∀ I, op (α.eval (Function.update I q true)) (β.eval (Function.update I q true)) ≤
      op (α.eval (Function.update I q false)) (β.eval (Function.update I q false))) := by
  have constEval : ∀ (γ : PropBasisFormula deMorganBasis V), γ.varCount q = 0 →
      ∀ I, γ.eval (Function.update I q false) = γ.eval (Function.update I q true) :=
    fun γ hz I ↦ PropBasisFormula.eval_congr fun r hr ↦ by
      simp [Function.update_of_ne (fun hEq : r = q ↦
        PropBasisFormula.varCount_eq_zero_iff.mp hz (hEq ▸ hr))]
  rcases (show α.varCount q = 0 ∧ β.varCount q ≤ 1 ∨ β.varCount q = 0 ∧ α.varCount q ≤ 1 by omega)
    with ⟨hz, hle⟩ | ⟨hz, hle⟩
  · exact (ihβ hle).imp (fun h I ↦ hop _ _ _ _ (constEval α hz I).le (h I))
      (fun h I ↦ hop _ _ _ _ (constEval α hz I).symm.le (h I))
  · exact (ihα hle).imp (fun h I ↦ hop _ _ _ _ (h I) (constEval β hz I).le)
      (fun h I ↦ hop _ _ _ _ (h I) (constEval β hz I).symm.le)
private lemma eval_mono_or_antitone_of_varCount_le_one {V : Type u} [DecidableEq V]
    (ω : PropBasisFormula deMorganBasis V) (q : V) (hq : ω.varCount q ≤ 1) : EvalMonoAt q ω := by
  have bnot_anti : ∀ {a b : Bool}, a ≤ b → (!b) ≤ (!a) := by decide
  induction ω with
  | var r => refine Or.inl fun I ↦ ?_; by_cases hrq : r = q <;> [subst hrq; skip] <;> simp [*]
  | app g hg args ih =>
    have hg' := mem_deMorganBasis_iff.mp hg
    rw [neg_def, conj_def, disj_def, verum_def, falsum_def] at hg'
    rcases hg' with rfl | rfl | rfl | rfl | rfl
    · simp only [PropBasisFormula.varCount_app, Fin.sum_univ_one] at hq
      exact (ih 0 hq).symm.imp (fun h0 I ↦ bnot_anti (h0 I)) (fun h0 I ↦ bnot_anti (h0 I))
    · simp only [PropBasisFormula.varCount_app, Fin.sum_univ_two] at hq
      exact binary_mono_step (· && ·) (by decide) q (args 0) (args 1) hq (ih 0) (ih 1)
    · simp only [PropBasisFormula.varCount_app, Fin.sum_univ_two] at hq
      exact binary_mono_step (· || ·) (by decide) q (args 0) (args 1) hq (ih 0) (ih 1)
    · exact Or.inl fun _ ↦ by simp
    · exact Or.inl fun _ ↦ by simp
/-- Every `PL[deMorganBasis]`-representation of `(f, i)` forces `f.IsMonotoneIn i`. -/
theorem isMonotoneIn_of_isPLRepresentationAt_deMorganBasis {V : Type u} {f : BooleanOp}
    {i : Fin f.arity} {p : Fin f.arity → V} {ω : PropBasisFormula deMorganBasis V}
    (h : IsPLRepresentationAt deMorganBasis f i p ω) : f.IsMonotoneIn i := by
  classical
  have hupd : ∀ (a : Fin f.arity → Bool) (b : Bool),
      ω.eval (Function.update (PropBasisFormula.tupleVal p a) (p i) b) =
        f (Function.update a i b) := fun a b ↦ by
    rw [h.eval_eq]; congr 1; ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Function.update_of_ne (h.1.ne hji),
        PropBasisFormula.tupleVal_apply h.1]
  rw [isMonotoneIn_iff]
  refine (eval_mono_or_antitone_of_varCount_le_one ω (p i) h.2.2.2).imp
    (fun hm a ↦ by simpa [hupd a false, hupd a true] using hm (PropBasisFormula.tupleVal p a))
    (fun ha a ↦ by simpa [hupd a false, hupd a true] using ha (PropBasisFormula.tupleVal p a))
/-- Ternary majority `{maj}` admits `PL[{∧, ∨}]`-representations via
`(p₁ ∧ (p₂ ∨ p₃)) ∨ (p₂ ∧ p₃)`. -/
theorem hasRepresentations_maj_conj_disj (V : Type u) :
    HasRepresentations V {maj} {conj, disj} := by
  intro f hf _; rw [Set.mem_singleton_iff.mp hf, maj_def]
  have h0 : HasCoordRepresentation V {conj, disj} ⟨3, fun a ↦ decide
      (2 ≤ (if a 0 then 1 else 0) + (if a 1 then 1 else 0) + (if a 2 then 1 else 0))⟩ 0 := by
    intro p hp
    let hc : conj ∈ ({conj, disj} : Set BooleanOp) := Set.mem_insert _ _
    let hd : disj ∈ ({conj, disj} : Set BooleanOp) :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    let ω : PropBasisFormula {conj, disj} V :=
      ((PropBasisFormula.var (p 0)).conj hc
        ((PropBasisFormula.var (p 1)).disj hd (.var (p 2)))).disj hd
        ((PropBasisFormula.var (p 1)).conj hc (.var (p 2)))
    refine ⟨ω, hp, fun q hq ↦ ?_, funext fun a ↦ ?_, ?_⟩
    · simp only [ω, PropBasisFormula.vars_disj, PropBasisFormula.vars_conj,
        PropBasisFormula.vars_var, Set.mem_union, Set.mem_singleton_iff] at hq
      rcases hq with (rfl | rfl | rfl) | (rfl | rfl) <;> exact ⟨_, rfl⟩
    · simp only [ω, PropBasisFormula.semFun_apply, PropBasisFormula.eval_disj,
        PropBasisFormula.eval_conj, PropBasisFormula.eval_var, PropBasisFormula.tupleVal_apply hp]
      cases a 0 <;> cases a 1 <;> cases a 2 <;> decide
    · simp [ω, PropBasisFormula.varCount_var_self,
        PropBasisFormula.varCount_var_of_ne (hp.ne (by decide : (1 : Fin 3) ≠ 0)),
        PropBasisFormula.varCount_var_of_ne (hp.ne (by decide : (2 : Fin 3) ≠ 0))]
  intro i; rw [← Equiv.swap_apply_left (0 : Fin 3) i]
  refine hasCoordRepresentation_of_perm (Equiv.swap 0 i) (fun a ↦ ?_) h0
  change maj (a ∘ Equiv.swap 0 i) = maj a; simp only [maj_apply_eq_or]
  fin_cases i <;> decide +revert
/-- Over any nontrivial `V`, `↔` does not admit `PL[deMorganBasis]`-representations. -/
theorem not_hasOpRepresentations_biimp_deMorganBasis (V : Type u) [Nontrivial V] :
    ¬ HasOpRepresentations V deMorganBasis biimp := by
  intro hrep; obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  let p : Fin 2 → V := Fin.cons x (fun _ : Fin 1 ↦ y)
  have hp : Function.Injective p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  refine not_isLocallyMonotone_biimp (isLocallyMonotone_iff _ |>.mpr fun i ↦ ?_)
  exact isMonotoneIn_of_isPLRepresentationAt_deMorganBasis (hrep i p hp).choose_spec
/-- Over any nontrivial `V`, `{↔}` does not admit `PL[{¬, ∧, ∨}]`-representations. -/
theorem not_hasRepresentations_biimp_neg_conj_disj (V : Type u) [Nontrivial V] :
    ¬ HasRepresentations V {biimp} {neg, conj, disj} := by
  intro hrep
  have hsub : ({neg, conj, disj} : Set BooleanOp) ⊆ deMorganBasis := by
    rintro g (rfl | rfl | rfl) <;>
      simp [neg_mem_deMorganBasis, conj_mem_deMorganBasis, disj_mem_deMorganBasis]
  exact not_hasOpRepresentations_biimp_deMorganBasis V
    ((hrep.mono_right hsub) biimp (Set.mem_singleton _) (by decide))

/-! ### Characterizing Representations in `PL[extDeMorganBasis]` and `PL[deMorganBasis]` -/

/-- Witness that `(α ∧ β) ∨ (¬(α ∧ β) ∧ (p_k ↔ (α ∧ ¬β)))` is not logically equivalent to
`(p_k ∧ α) ∨ (¬p_k ∧ β)` when `α = ⊥`, `β = ⊥`, and `I = fun _ ↦ false`. -/
theorem not_equiv_paper_boole_shannon_display {V : Type u} (pk : V) :
    let s := deMorganBasis_subset_extDeMorganBasis
    let hneg := s neg_mem_deMorganBasis; let hconj := s conj_mem_deMorganBasis
    let hdisj := s disj_mem_deMorganBasis; let hbiimp := biimp_mem_extDeMorganBasis
    let α : PropBasisFormula extDeMorganBasis V := .falsum (s falsum_mem_deMorganBasis)
    let β : PropBasisFormula extDeMorganBasis V := .falsum (s falsum_mem_deMorganBasis)
    let vpk : PropBasisFormula extDeMorganBasis V := .var pk
    ¬ PropBasisFormula.Equiv ((vpk.conj hconj α).disj hdisj ((vpk.neg hneg).conj hconj β))
      ((α.conj hconj β).disj hdisj (((α.conj hconj β).neg hneg).conj hconj
        (vpk.biimp hbiimp (α.conj hconj (β.neg hneg))))) :=
  fun heq ↦ by simpa using PropBasisFormula.equiv_iff.mp heq (fun _ ↦ false)
/-- Repaired Boole–Shannon single-occurrence identity `(pk ∧ α) ∨ (¬pk ∧ β) ≡ (α ∧ β) ∨
((α ∨ β) ∧ (pk ↔ (α ∧ ¬β)))` in `PL[extDeMorganBasis]`. -/
theorem equiv_repaired_boole_shannon_display {V : Type u} (pk : V)
    (α β : PropBasisFormula extDeMorganBasis V) :
    let s := deMorganBasis_subset_extDeMorganBasis
    let hneg := s neg_mem_deMorganBasis; let hconj := s conj_mem_deMorganBasis
    let hdisj := s disj_mem_deMorganBasis; let hbiimp := biimp_mem_extDeMorganBasis
    let vpk : PropBasisFormula extDeMorganBasis V := .var pk
    PropBasisFormula.Equiv ((vpk.conj hconj α).disj hdisj ((vpk.neg hneg).conj hconj β))
      ((α.conj hconj β).disj hdisj ((α.disj hdisj β).conj hconj
        (vpk.biimp hbiimp (α.conj hconj (β.neg hneg))))) := by
  intro _ _ _ _ _ vpk; refine PropBasisFormula.equiv_iff.mpr fun I ↦ ?_
  simp only [vpk, PropBasisFormula.eval_disj, PropBasisFormula.eval_conj,
    PropBasisFormula.eval_var, PropBasisFormula.eval_neg, PropBasisFormula.eval_biimp]
  cases I pk <;> cases α.eval I <;> cases β.eval I <;> rfl
private lemma exists_deMorgan_cofactor {V : Type u} (f : BooleanOp) (i : Fin f.arity)
    {p : Fin f.arity → V} (hp : Function.Injective p) (b : Bool) :
    ∃ γ : PropBasisFormula deMorganBasis V, γ.vars ⊆ Set.range p ∧ γ.varCount (p i) = 0 ∧
      ∀ a : Fin f.arity → Bool,
        γ.eval (PropBasisFormula.tupleVal p a) = f (Function.update a i b) := by
  classical
  obtain ⟨ω₀, hvars₀, hsem₀⟩ := PropBasisFormula.exists_deMorgan_semFun_eq f.arity f.toFun hp
  let c : PropBasisFormula deMorganBasis V :=
    if b then .verum verum_mem_deMorganBasis else .falsum falsum_mem_deMorganBasis
  let σ : V → PropBasisFormula deMorganBasis V := fun q ↦ if q = p i then c else .var q
  refine ⟨ω₀.bindVar σ, ?_, PropBasisFormula.varCount_bindVar_eq_zero fun q _ ↦ ?_, fun a ↦ ?_⟩
  · rw [PropBasisFormula.vars_bindVar]; exact Set.iUnion₂_subset fun q hq ↦ by
      dsimp only [σ]
      split_ifs <;> [cases b <;> simp [c]; exact Set.singleton_subset_iff.mpr (hvars₀ hq)]
  · dsimp only [σ]; split_ifs with hqi <;> [cases b <;> simp [c];
      exact PropBasisFormula.varCount_var_of_ne hqi]
  · rw [PropBasisFormula.eval_bindVar, PropBasisFormula.eval_eq_semFun hp hvars₀, hsem₀]
    congr 1; ext j; by_cases hji : j = i
    · subst hji; cases b <;> simp [σ, c]
    · simp [σ, hp.ne hji, Function.update_of_ne hji, PropBasisFormula.tupleVal_apply hp]
/-- Every Boolean operation `f` admits `PL[extDeMorganBasis]`-representations over `V`. -/
theorem hasOpRepresentations_extDeMorganBasis (V : Type u) (f : BooleanOp) :
    HasOpRepresentations V extDeMorganBasis f := by
  intro i p hp
  obtain ⟨α₀, hαv, hαc, hαe⟩ := exists_deMorgan_cofactor f i hp true
  obtain ⟨β₀, hβv, hβc, hβe⟩ := exists_deMorgan_cofactor f i hp false
  let s := deMorganBasis_subset_extDeMorganBasis
  let hneg := s neg_mem_deMorganBasis; let hconj := s conj_mem_deMorganBasis
  let hdisj := s disj_mem_deMorganBasis; let hbiimp := biimp_mem_extDeMorganBasis
  let α := α₀.castLE s; let β := β₀.castLE s
  let vpk : PropBasisFormula extDeMorganBasis V := .var (p i)
  let ω := (α.conj hconj β).disj hdisj
    ((α.disj hdisj β).conj hconj (vpk.biimp hbiimp (α.conj hconj (β.neg hneg))))
  refine ⟨ω, hp, by simp [ω, α, β, vpk, Set.insert_subset_iff, hαv, hβv], funext fun a ↦ ?_,
    by simp [ω, α, β, vpk, hαc, hβc]⟩
  rw [PropBasisFormula.semFun_apply, ← PropBasisFormula.equiv_iff.mp
    (equiv_repaired_boole_shannon_display (p i) α β) (PropBasisFormula.tupleVal p a)]
  simp [α, β, PropBasisFormula.tupleVal_apply hp, hαe a, hβe a]
  have hself := Function.update_eq_self i a
  cases hai : a i <;> rw [hai] at hself <;> simp [hself]
/-- Every locally monotone Boolean operation `f` admits `PL[deMorganBasis]`-representations. -/
theorem hasOpRepresentations_deMorganBasis_of_isLocallyMonotone (V : Type u) {f : BooleanOp}
    (hf : f.IsLocallyMonotone) : HasOpRepresentations V deMorganBasis f := by
  intro i p hp
  obtain ⟨α, hαv, hαc, hαe⟩ := exists_deMorgan_cofactor f i hp true
  obtain ⟨β, hβv, hβc, hβe⟩ := exists_deMorgan_cofactor f i hp false
  let vpk : PropBasisFormula deMorganBasis V := .var (p i)
  rcases (isMonotoneIn_iff f i).mp (isLocallyMonotone_iff f |>.mp hf i) with hinc | hdec
  · refine ⟨(α.conj conj_mem_deMorganBasis vpk).disj disj_mem_deMorganBasis β, hp,
      by simp [vpk, Set.insert_subset_iff, hαv, hβv], funext fun a ↦ ?_, by simp [vpk, hαc, hβc]⟩
    simp only [vpk, PropBasisFormula.semFun_apply, PropBasisFormula.eval_disj,
      PropBasisFormula.eval_conj, PropBasisFormula.eval_var, PropBasisFormula.tupleVal_apply hp,
      hαe a, hβe a]; have hle := hinc a; have hself := Function.update_eq_self i a
    cases hai : a i <;> rw [hai] at hself
    · simp [hself]
    · rw [hself] at hle ⊢; cases hfa : f.toFun a <;>
        cases hfb : f.toFun (Function.update a i false) <;> simp_all [Bool.le_iff_imp]
  · refine ⟨(β.conj conj_mem_deMorganBasis (vpk.neg neg_mem_deMorganBasis)).disj
      disj_mem_deMorganBasis α, hp, by simp [vpk, Set.insert_subset_iff, hαv, hβv],
      funext fun a ↦ ?_, by simp [vpk, hαc, hβc]⟩
    simp only [vpk, PropBasisFormula.semFun_apply, PropBasisFormula.eval_disj,
      PropBasisFormula.eval_conj, PropBasisFormula.eval_neg, PropBasisFormula.eval_var,
      PropBasisFormula.tupleVal_apply hp, hαe a, hβe a]
    have hle := hdec a; have hself := Function.update_eq_self i a
    cases hai : a i <;> rw [hai] at hself
    · rw [hself] at hle ⊢; cases hfa : f.toFun a <;>
        cases hfb : f.toFun (Function.update a i true) <;> simp_all [Bool.le_iff_imp]
    · simp [hself]
/-- Over infinite `V`, `f` has `PL[deMorganBasis]`-representations iff `f.IsLocallyMonotone`. -/
theorem hasOpRepresentations_deMorganBasis_iff_isLocallyMonotone (V : Type u) [Infinite V]
    (f : BooleanOp) : HasOpRepresentations V deMorganBasis f ↔ f.IsLocallyMonotone := by
  refine ⟨fun hrep ↦ isLocallyMonotone_iff f |>.mpr fun i ↦ ?_,
    hasOpRepresentations_deMorganBasis_of_isLocallyMonotone V⟩
  obtain ⟨ω, hω⟩ := hrep i (fun j ↦ Infinite.natEmbedding V j.val)
    ((Infinite.natEmbedding V).injective.comp Fin.val_injective)
  exact isMonotoneIn_of_isPLRepresentationAt_deMorganBasis hω
/-- Every locally monotone set `F` admits `PL[deMorganBasis]`-representations over `V`. -/
theorem hasRepresentations_deMorganBasis_of_forall_isLocallyMonotone {V : Type u}
    {F : Set BooleanOp} (hF : ∀ f ∈ F, f.IsLocallyMonotone) :
    HasRepresentations V F deMorganBasis :=
  fun f hf _ ↦ hasOpRepresentations_deMorganBasis_of_isLocallyMonotone V (hF f hf)
/-- Every set `F` of Boolean operations admits `PL[extDeMorganBasis]`-representations over `V`. -/
theorem hasRepresentations_extDeMorganBasis_all (V : Type u) (F : Set BooleanOp) :
    HasRepresentations V F extDeMorganBasis :=
  fun f _ _ ↦ hasOpRepresentations_extDeMorganBasis V f

/-! ### Synthesizing Representations of `deMorganBasis` and `extDeMorganBasis` in `PL[G]` -/

private lemma exists_nat_threshold (F : ℕ → Bool) (h0 : F 0 = true) :
    ∀ ℓ : ℕ, F ℓ = false → ∃ m < ℓ, F m = true ∧ F (m + 1) = false
  | 0, h => by rw [h0] at h; cases h
  | k + 1, hk1 => by
    cases hfk : F k
    · exact let ⟨m, hm, ht, hf⟩ := exists_nat_threshold F h0 k hfk
        ⟨m, Nat.lt_succ_of_lt hm, ht, hf⟩
    · exact ⟨k, Nat.lt_succ_self k, hfk, hk1⟩
private lemma varCount_bindVar_le_of_single {V₁ V₂ : Type*} {F : Set BooleanOp}
    {σ : V₁ → PropBasisFormula F V₂} {φ : PropBasisFormula F V₁} (p₀ : V₁) (q : V₂)
    (hothers : ∀ p ∈ φ.vars, p ≠ p₀ → (σ p).varCount q = 0) :
    (φ.bindVar σ).varCount q ≤ φ.varCount p₀ * (σ p₀).varCount q := by
  classical
  rw [PropBasisFormula.varCount_bindVar]; by_cases hp₀ : p₀ ∈ φ.finite_vars.toFinset
  · rw [Finset.sum_eq_single p₀
      (fun p hp hne ↦ by rw [hothers p (φ.finite_vars.mem_toFinset.mp hp) hne, mul_zero])
      (fun hno ↦ absurd hp₀ hno)]
  · rw [Finset.sum_eq_zero fun p hp ↦ by
      rw [hothers p (φ.finite_vars.mem_toFinset.mp hp) (fun hEq ↦ hp₀ (hEq ▸ hp)), mul_zero]]
    exact Nat.zero_le _
private def applyUnary {V : Type u} {G : Set BooleanOp} (φ₁ : PropBasisFormula G (Fin 1))
    (ψ : PropBasisFormula G V) : PropBasisFormula G V := φ₁.bindVar (fun _ ↦ ψ)
private lemma applyUnary_vars_subset {V : Type u} {G : Set BooleanOp}
    (φ₁ : PropBasisFormula G (Fin 1)) (ψ : PropBasisFormula G V) :
    (applyUnary φ₁ ψ).vars ⊆ ψ.vars :=
  by rw [applyUnary, PropBasisFormula.vars_bindVar]; exact Set.iUnion₂_subset fun _ _ ↦ .rfl
private lemma applyUnary_varCount_le {V : Type u} {G : Set BooleanOp}
    {φ₁ : PropBasisFormula G (Fin 1)} (hcnt : φ₁.varCount 0 ≤ 1) (ψ : PropBasisFormula G V)
    (q : V) : (applyUnary φ₁ ψ).varCount q ≤ ψ.varCount q :=
  (varCount_bindVar_le_of_single 0 q fun j _ hj0 ↦ absurd (Fin.eq_zero j) hj0).trans
    (by simpa using Nat.mul_le_mul_right (ψ.varCount q) hcnt)
private lemma applyUnary_eval {V : Type u} {G : Set BooleanOp} (φ₁ : PropBasisFormula G (Fin 1))
    (ψ : PropBasisFormula G V) (I : V → Bool) :
    (applyUnary φ₁ ψ).eval I = φ₁.eval (fun _ ↦ ψ.eval I) :=
  PropBasisFormula.eval_bindVar I (fun _ ↦ ψ) φ₁
private lemma exists_single_occ_neg_template {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hfals : falsum ∈ G) (hver : verum ∈ G) (x₀ : V) :
    ∃ φNeg : PropBasisFormula G (Fin 1),
      φNeg.varCount 0 ≤ 1 ∧ ∀ J : Fin 1 → Bool, φNeg.eval J = !(J 0) := by
  obtain ⟨α, hα⟩ := (isComplete_iff.mp hG) ((PropBasisFormula.var x₀).neg neg_mem_deMorganBasis)
  have hα_eval : ∀ I : V → Bool, α.eval I = !(I x₀) :=
    fun I ↦ by simpa using PropBasisFormula.equiv_iff.mp hα I
  let seq : ℕ → Fin α.varLeafCount → Bool := fun m j ↦ decide (j.val < m)
  have hseq0 : α.linearize.eval (seq 0) = true := by
    rw [show seq 0 = (fun _ : V ↦ false) ∘ α.occVar by ext j; simp [seq],
      PropBasisFormula.eval_linearize, hα_eval]; rfl
  have hseqℓ : α.linearize.eval (seq α.varLeafCount) = false := by
    rw [show seq α.varLeafCount = (fun _ : V ↦ true) ∘ α.occVar by ext j; simp [seq, j.isLt],
      PropBasisFormula.eval_linearize, hα_eval]; rfl
  obtain ⟨m, hm, hmt, hmf⟩ :=
    exists_nat_threshold (fun n ↦ α.linearize.eval (seq n)) hseq0 α.varLeafCount hseqℓ
  let i₀ : Fin α.varLeafCount := ⟨m, hm⟩
  let σ : Fin α.varLeafCount → PropBasisFormula G (Fin 1) := fun j ↦
    if j.val < m then .verum hver else if j = i₀ then .var 0 else .falsum hfals
  refine ⟨α.linearize.bindVar σ, (varCount_bindVar_le_of_single i₀ 0 fun j _ hji ↦ by
      by_cases hlt : j.val < m <;> simp [σ, hlt, hji]).trans
    (by rw [PropBasisFormula.varCount_linearize]; dsimp only [σ, i₀]; simp), fun J ↦ ?_⟩
  rw [PropBasisFormula.eval_bindVar]; cases hJ : J 0
  · rw [show (fun j ↦ (σ j).eval J) = seq m by ext j; by_cases hlt : j.val < m <;>
      [simp [σ, seq, hlt]; (by_cases hji : j = i₀ <;> simp [σ, seq, i₀, hlt, hji, hJ])], hmt]; rfl
  · rw [show (fun j ↦ (σ j).eval J) = seq (m + 1) by
      ext j; by_cases hlt : j.val < m
      · simp [σ, seq, hlt, Nat.lt_succ_of_lt hlt]
      · by_cases hji : j = i₀
        · subst hji; simp [σ, seq, i₀, hJ]
        · have hgt : m < j.val :=
            Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) fun h ↦ hji (Fin.ext h.symm)
          simp [σ, seq, hlt, hji, Nat.not_lt.mpr (Nat.succ_le_of_lt hgt)], hmf]; rfl
private lemma hasCoordRepresentation_mk_neg {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hfals : falsum ∈ G) (hver : verum ∈ G) :
    HasCoordRepresentation V G ⟨1, fun a ↦ !(a 0)⟩ 0 := by
  intro p hp; obtain ⟨φNeg, hcnt, heval⟩ := exists_single_occ_neg_template hG hfals hver (p 0)
  refine ⟨applyUnary φNeg (.var (p 0)), hp, (applyUnary_vars_subset φNeg _).trans (by simp),
    funext fun a ↦ by simp [PropBasisFormula.semFun_apply, applyUnary_eval, heval,
      PropBasisFormula.tupleVal_apply hp],
    by simpa using applyUnary_varCount_le hcnt (.var (p 0)) (p 0)⟩
/-- Complete `G` containing `⊥` and `⊤` admits `PL[G]`-representations of `(¬, 0)`. -/
theorem hasCoordRepresentation_neg {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hfals : falsum ∈ G) (hver : verum ∈ G) :
    HasCoordRepresentation V G neg ⟨0, by decide⟩ := hasCoordRepresentation_mk_neg hG hfals hver
/-- Complete `G` containing `⊥` and `⊤` admits `PL[G]`-representations of negation. -/
theorem hasOpRepresentations_neg {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hfals : falsum ∈ G) (hver : verum ∈ G) :
    HasOpRepresentations V G neg := by
  rw [neg_def]; intro i; fin_cases i; exact hasCoordRepresentation_mk_neg hG hfals hver
private def gammaFormula {V : Type u} {G : Set BooleanOp} (hver : verum ∈ G) (hfals : falsum ∈ G)
    (φNeg : PropBasisFormula G (Fin 1)) {k : ℕ} (i₀ : Fin k) (a b : Fin k → Bool)
    (p₀ p₁ : V) (j : Fin k) : PropBasisFormula G V :=
  if j = i₀ then .var p₀ else match a j, b j with
    | true, true => .verum hver | false, false => .falsum hfals
    | false, true => applyUnary φNeg (.var p₁) | true, false => .var p₁
private lemma gammaFormula_vars_subset_range {V : Type u} {G : Set BooleanOp}
    (hver : verum ∈ G) (hfals : falsum ∈ G) (φNeg : PropBasisFormula G (Fin 1)) {k : ℕ}
    (i₀ : Fin k) (a b : Fin k → Bool) (p : Fin 2 → V) (j : Fin k) :
    (gammaFormula hver hfals φNeg i₀ a b (p 0) (p 1) j).vars ⊆ Set.range p := by
  dsimp only [gammaFormula]; split_ifs
  · exact Set.singleton_subset_iff.mpr ⟨0, rfl⟩
  · cases a j <;> cases b j <;> [simp;
      exact (applyUnary_vars_subset φNeg _).trans (Set.singleton_subset_iff.mpr ⟨1, rfl⟩);
      exact Set.singleton_subset_iff.mpr ⟨1, rfl⟩; simp]
private lemma gammaFormula_varCount_p0_of_ne {V : Type u} {G : Set BooleanOp}
    (hver : verum ∈ G) (hfals : falsum ∈ G) (φNeg : PropBasisFormula G (Fin 1)) {k : ℕ}
    (i₀ : Fin k) (a b : Fin k → Bool) {p₀ p₁ : V} (hp01 : p₀ ≠ p₁) {j : Fin k} (hji : j ≠ i₀) :
    (gammaFormula hver hfals φNeg i₀ a b p₀ p₁ j).varCount p₀ = 0 := by
  refine PropBasisFormula.varCount_eq_zero_iff.mpr fun hmem ↦ hp01 (Set.mem_singleton_iff.mp ?_)
  exact (show (gammaFormula hver hfals φNeg i₀ a b p₀ p₁ j).vars ⊆ {p₁} by
    simp only [gammaFormula, hji, ↓reduceIte]; cases a j <;> cases b j <;>
      [simp; exact (applyUnary_vars_subset φNeg _).trans (by simp); exact .rfl; simp]) hmem
private lemma gammaFormula_eval {V : Type u} {G : Set BooleanOp} (hver : verum ∈ G)
    (hfals : falsum ∈ G) {φNeg : PropBasisFormula G (Fin 1)}
    (hNeg : ∀ J : Fin 1 → Bool, φNeg.eval J = !(J 0)) {k : ℕ} (i₀ : Fin k) (a b : Fin k → Bool)
    (p₀ p₁ : V) (I : V → Bool) :
    (fun j : Fin k ↦ (gammaFormula hver hfals φNeg i₀ a b p₀ p₁ j).eval I) =
      Function.update (if I p₁ then a else b) i₀ (I p₀) := by
  ext j; by_cases hji : j = i₀
  · subst hji; simp [gammaFormula]
  · simp only [gammaFormula, hji, ↓reduceIte, Function.update_of_ne hji]
    cases h1 : I p₁ <;> cases ha : a j <;> cases hb : b j <;>
      simp [applyUnary_eval, hNeg, h1, ha, hb]
private lemma bindVar_singleOcc_preserve {V : Type u} {G : Set BooleanOp} {n : ℕ}
    {p : Fin n → V} {p₀ : V} {ψ : PropBasisFormula G V} (hvars : ψ.vars ⊆ Set.range p)
    (hcnt : ψ.varCount p₀ ≤ 1) {σ : V → PropBasisFormula G V}
    (hσ_vars : ∀ q ∈ ψ.vars, (σ q).vars ⊆ {q}) (hσ0 : (σ p₀).varCount p₀ ≤ 1) :
    (ψ.bindVar σ).vars ⊆ Set.range p ∧ (ψ.bindVar σ).varCount p₀ ≤ 1 :=
  ⟨by rw [PropBasisFormula.vars_bindVar]; exact Set.iUnion₂_subset fun q hq ↦
      (hσ_vars q hq).trans (Set.singleton_subset_iff.mpr (hvars hq)),
    (varCount_bindVar_le_of_single p₀ p₀ fun q hq hne ↦
      PropBasisFormula.varCount_eq_zero_iff.mpr fun hm ↦
        hne (Set.mem_singleton_iff.mp (hσ_vars q hq hm)).symm).trans (Nat.mul_le_mul hcnt hσ0)⟩
private lemma hasCoordRepresentation_mk_disj_zero {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hver : verum ∈ G) (hfals : falsum ∈ G) :
    HasCoordRepresentation V G ⟨2, fun a ↦ a 0 || a 1⟩ 0 := by
  classical
  intro p hp; have hp01 : p 0 ≠ p 1 := hp.ne (by decide)
  obtain ⟨φNeg, hNegCnt, hNegEval⟩ := exists_single_occ_neg_template hG hfals hver (p 0)
  obtain ⟨α, hα⟩ := (isComplete_iff.mp hG)
    ((PropBasisFormula.var (p 0)).disj disj_mem_deMorganBasis (.var (p 1)))
  have hα_eval : ∀ I : V → Bool, α.eval I = (I (p 0) || I (p 1)) :=
    fun I ↦ by simpa using PropBasisFormula.equiv_iff.mp hα I
  let S₁ := Finset.univ.filter (fun j : Fin α.varLeafCount ↦ α.occVar j = p 0)
  let S₂ := Finset.univ.filter (fun j : Fin α.varLeafCount ↦ α.occVar j = p 1)
  let fα : (Fin α.varLeafCount → Bool) → Bool := fun c ↦ α.linearize.eval c
  have hnotAff : ¬ (BooleanOp.mk α.varLeafCount fα).IsAffine := by
    refine not_isAffine_of_disjoint_or
      (PropBasisFormula.disjoint_filter_occVar_eq α hp01) fα ?_ ?_ ?_ ?_
    · change α.linearize.eval ((fun _ : V ↦ false) ∘ α.occVar) = false
      rw [PropBasisFormula.eval_linearize, hα_eval]; rfl
    · rw [show (fun j ↦ decide (j ∈ S₁)) = (fun q : V ↦ decide (q = p 0)) ∘ α.occVar by
        ext j; simp [S₁]]; simp [fα, PropBasisFormula.eval_linearize, hα_eval]
    · rw [show (fun j ↦ decide (j ∈ S₂)) = (fun q : V ↦ decide (q = p 1)) ∘ α.occVar by
        ext j; simp [S₂]]; simp [fα, PropBasisFormula.eval_linearize, hα_eval]
    · rw [show (fun j ↦ decide (j ∈ S₁ ∪ S₂)) = (fun q : V ↦
          decide (q = p 0) || decide (q = p 1)) ∘ α.occVar by
        ext j; simp [S₁, S₂, Bool.decide_or]]
      simp [fα, PropBasisFormula.eval_linearize, hα_eval]
  obtain ⟨i₀, a, b, haEq, hbNe⟩ := not_isAffine_iff.mp hnotAff
  let predis := α.linearize.bindVar (gammaFormula hver hfals φNeg i₀ a b (p 0) (p 1))
  have hpredis : predis.vars ⊆ Set.range p ∧ predis.varCount (p 0) ≤ 1 :=
    ⟨by rw [PropBasisFormula.vars_bindVar]; exact Set.iUnion₂_subset fun j _ ↦
        gammaFormula_vars_subset_range hver hfals φNeg i₀ a b p j,
      (varCount_bindVar_le_of_single i₀ (p 0) fun _ _ hji ↦
        gammaFormula_varCount_p0_of_ne hver hfals φNeg i₀ a b hp01 hji).trans
        (by rw [PropBasisFormula.varCount_linearize]; simp [gammaFormula])⟩
  let ca := fα (Function.update a i₀ true)
  let cb0 := fα (Function.update b i₀ false); let cb1 := fα (Function.update b i₀ true)
  have hpredis_eval : ∀ I : V → Bool,
      predis.eval I = (if I (p 1) then ca else if I (p 0) then cb1 else cb0) := fun I ↦ by
    dsimp only [predis]
    rw [PropBasisFormula.eval_bindVar, gammaFormula_eval hver hfals hNegEval i₀ a b (p 0) (p 1) I]
    cases I (p 1) <;> cases I (p 0) <;> [rfl; rfl; exact haEq; rfl]
  let predis₁ := if ca then predis else applyUnary φNeg predis
  have hpredis₁ : predis₁.vars ⊆ Set.range p ∧ predis₁.varCount (p 0) ≤ 1 := by
    dsimp only [predis₁]; split_ifs <;> [exact hpredis;
      exact ⟨(applyUnary_vars_subset φNeg _).trans hpredis.1,
        (applyUnary_varCount_le hNegCnt _ _).trans hpredis.2⟩]
  let db0 := if ca then cb0 else !cb0; let db1 := if ca then cb1 else !cb1
  have hdbNe : db0 ≠ db1 := by
    change cb0 ≠ cb1 at hbNe; dsimp only [db0, db1]
    cases ca <;> cases h0 : cb0 <;> cases h1 : cb1 <;> simp_all
  have hpredis₁_eval : ∀ I : V → Bool,
      predis₁.eval I = (if I (p 1) then true else if I (p 0) then db1 else db0) := fun I ↦ by
    dsimp only [predis₁, db0, db1]; cases hca : ca <;> cases h1 : I (p 1) <;>
      cases h0 : I (p 0) <;> simp [applyUnary_eval, hNegEval, hpredis_eval, hca, h1, h0]
  let σFlip : V → PropBasisFormula G V :=
    fun q ↦ if q = p 0 then applyUnary φNeg (.var (p 0)) else .var q
  let predis₂ := if db0 then predis₁.bindVar σFlip else predis₁
  have hpredis₂ : predis₂.vars ⊆ Set.range p ∧ predis₂.varCount (p 0) ≤ 1 := by
    dsimp only [predis₂]; split_ifs <;> [exact bindVar_singleOcc_preserve hpredis₁.1 hpredis₁.2
      (fun q _ ↦ by dsimp only [σFlip]; split_ifs with hq <;>
        [exact hq ▸ applyUnary_vars_subset φNeg _; exact .rfl])
      (by simpa [σFlip] using applyUnary_varCount_le hNegCnt (.var (p 0)) (p 0)); exact hpredis₁]
  refine ⟨predis₂, hp, hpredis₂.1, funext fun c ↦ ?_, hpredis₂.2⟩
  rw [PropBasisFormula.semFun_apply, BooleanOp.mk_apply]; let I := PropBasisFormula.tupleVal p c
  have hI0 : I (p 0) = c 0 := PropBasisFormula.tupleVal_apply hp c 0
  have hI1 : I (p 1) = c 1 := PropBasisFormula.tupleVal_apply hp c 1
  change predis₂.eval I = (c 0 || c 1); rw [← hI0, ← hI1]; dsimp only [predis₂]; cases hdb0 : db0
  · have hdb1 : db1 = true := by cases h1 : db1 <;> simp_all
    simp [Bool.false_eq_true, ↓reduceIte, hpredis₁_eval, hdb0, hdb1, Bool.or_comm]
  · have hdb1 : db1 = false := by cases h1 : db1 <;> simp_all
    simp [PropBasisFormula.eval_bindVar, hpredis₁_eval, hdb0, hdb1, σFlip, applyUnary_eval,
      hNegEval, hp01.symm, Bool.or_comm]
/-- Complete `G` containing `⊤` and `⊥` admits `PL[G]`-representations of `(∨, 0)`. -/
theorem hasCoordRepresentation_disj_zero {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G)
    (hver : verum ∈ G) (hfals : falsum ∈ G) : HasCoordRepresentation V G disj ⟨0, by decide⟩ :=
  hasCoordRepresentation_mk_disj_zero hG hver hfals
/-- Complete `G` containing `⊤` and `⊥` admits `PL[G]`-representations of `(∨, 1)`. -/
theorem hasCoordRepresentation_disj_one {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G)
    (hver : verum ∈ G) (hfals : falsum ∈ G) : HasCoordRepresentation V G disj ⟨1, by decide⟩ :=
  hasCoordRepresentation_mk_two_symm (fun a ↦ by simp [Bool.or_comm])
    (hasCoordRepresentation_mk_disj_zero hG hver hfals)
/-- Complete `G` containing `⊤` and `⊥` admits `PL[G]`-representations of disjunction. -/
theorem hasOpRepresentations_disj {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G)
    (hver : verum ∈ G) (hfals : falsum ∈ G) : HasOpRepresentations V G disj := by
  rw [disj_def]; intro i; fin_cases i
  · exact hasCoordRepresentation_mk_disj_zero hG hver hfals
  · exact hasCoordRepresentation_disj_one hG hver hfals
/-- Complete `G` containing `⊤` and `⊥` admits `PL[G]`-representations of conjunction. -/
theorem hasOpRepresentations_conj {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G)
    (hver : verum ∈ G) (hfals : falsum ∈ G) : HasOpRepresentations V G conj := by
  rw [conj_def]
  have h0 : HasCoordRepresentation V G ⟨2, fun a ↦ a 0 && a 1⟩ 0 := fun p hp ↦ by
    obtain ⟨φNeg, hNegCnt, hNegEval⟩ := exists_single_occ_neg_template hG hfals hver (p 0)
    obtain ⟨ωDisj, hDisjRep⟩ := hasCoordRepresentation_mk_disj_zero hG hver hfals p hp
    let σNeg : V → PropBasisFormula G V := fun q ↦ applyUnary φNeg (.var q)
    have hbd := bindVar_singleOcc_preserve hDisjRep.2.1 hDisjRep.2.2.2
      (fun q _ ↦ applyUnary_vars_subset φNeg (.var q))
      (by simpa [σNeg] using applyUnary_varCount_le hNegCnt (.var (p 0)) (p 0))
    exact ⟨applyUnary φNeg (ωDisj.bindVar σNeg), hp, (applyUnary_vars_subset φNeg _).trans hbd.1,
      funext fun a ↦ by simp [PropBasisFormula.semFun_apply, applyUnary_eval, hNegEval,
        PropBasisFormula.eval_bindVar, hDisjRep.eval_eq, σNeg,
        PropBasisFormula.tupleVal_apply hp], (applyUnary_varCount_le hNegCnt _ _).trans hbd.2⟩
  intro i; fin_cases i <;>
    [exact h0; exact hasCoordRepresentation_mk_two_symm (fun a ↦ by simp [Bool.and_comm]) h0]
private lemma hasCoordRepresentation_mk_biimp_zero {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hver : verum ∈ G) (hfals : falsum ∈ G)
    (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    HasCoordRepresentation V G ⟨2, fun a ↦ a 0 == a 1⟩ 0 := by
  intro p hp; have hp01 : p 0 ≠ p 1 := hp.ne (by decide)
  obtain ⟨φNeg, _, hNegEval⟩ := exists_single_occ_neg_template hG hfals hver (p 0)
  obtain ⟨g, hgG, hgNon⟩ := hnon
  obtain ⟨i₀, a, b, ha0, ha1, hb0, hb1⟩ := not_isLocallyMonotone_iff.mp hgNon
  refine ⟨PropBasisFormula.app g hgG (gammaFormula hver hfals φNeg i₀ a b (p 0) (p 1)),
    hp, ?_, funext fun c ↦ ?_, ?_⟩
  · simpa only [PropBasisFormula.vars_app] using
      Set.iUnion_subset (gammaFormula_vars_subset_range hver hfals φNeg i₀ a b p)
  · rw [PropBasisFormula.semFun_apply, BooleanOp.mk_apply]; let I := PropBasisFormula.tupleVal p c
    have hI0 : I (p 0) = c 0 := PropBasisFormula.tupleVal_apply hp c 0
    have hI1 : I (p 1) = c 1 := PropBasisFormula.tupleVal_apply hp c 1
    change (PropBasisFormula.app g hgG (gammaFormula hver hfals φNeg i₀ a b (p 0) (p 1))).eval I =
      (c 0 == c 1)
    rw [← hI0, ← hI1, PropBasisFormula.eval_app, gammaFormula_eval hver hfals hNegEval]
    cases I (p 1) <;> cases I (p 0) <;> [exact hb0; exact hb1; exact ha0; exact ha1]
  · simp only [PropBasisFormula.varCount_app]
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ gammaFormula_varCount_p0_of_ne hver hfals φNeg i₀ a
      b hp01 hji) (fun hno ↦ absurd (Finset.mem_univ i₀) hno)]; simp [gammaFormula]
/-- Complete `G` with `⊤`, `⊥`, and a non-locally-monotone operation represents `(↔, 0)`. -/
theorem hasCoordRepresentation_biimp_zero {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G)
    (hver : verum ∈ G) (hfals : falsum ∈ G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    HasCoordRepresentation V G biimp ⟨0, by decide⟩ :=
  hasCoordRepresentation_mk_biimp_zero hG hver hfals hnon
/-- Complete `G` with `⊤`, `⊥`, and a non-locally-monotone operation represents `(↔, 1)`. -/
theorem hasCoordRepresentation_biimp_one {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G)
    (hver : verum ∈ G) (hfals : falsum ∈ G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    HasCoordRepresentation V G biimp ⟨1, by decide⟩ :=
  hasCoordRepresentation_mk_two_symm (fun a ↦ by simp [Bool.beq_comm])
    (hasCoordRepresentation_mk_biimp_zero hG hver hfals hnon)
/-- Complete `G` with `⊤`, `⊥`, and a non-locally-monotone operation represents `↔`. -/
theorem hasOpRepresentations_biimp {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G)
    (hver : verum ∈ G) (hfals : falsum ∈ G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    HasOpRepresentations V G biimp := by
  rw [biimp_def]; intro i; fin_cases i
  · exact hasCoordRepresentation_mk_biimp_zero hG hver hfals hnon
  · exact hasCoordRepresentation_biimp_one hG hver hfals hnon
/-- Every complete Boolean basis `G` containing `⊤` and `⊥` represents `deMorganBasis`. -/
theorem hasRepresentations_deMorganBasis_of_isComplete {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hver : verum ∈ G) (hfals : falsum ∈ G) :
    HasRepresentations V deMorganBasis G := fun f hf hpos ↦ by
  rcases mem_deMorganBasis_iff.mp hf with rfl | rfl | rfl | rfl | rfl <;>
    first | exact hasOpRepresentations_neg hG hfals hver |
      exact hasOpRepresentations_conj hG hver hfals |
      exact hasOpRepresentations_disj hG hver hfals | exact absurd hpos (by decide)
/-- Every complete `G` with `⊤`, `⊥`, and a non-locally-monotone operation represents
`extDeMorganBasis`. -/
theorem hasRepresentations_extDeMorganBasis_of_isComplete {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) (hver : verum ∈ G) (hfals : falsum ∈ G)
    (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    HasRepresentations V extDeMorganBasis G := fun f hf hpos ↦ by
  rcases mem_extDeMorganBasis_iff.mp hf with hdm | rfl
  · exact hasRepresentations_deMorganBasis_of_isComplete hG hver hfals f hdm hpos
  · exact hasOpRepresentations_biimp hG hver hfals hnon

end Papers.arxiv_2408_11651
