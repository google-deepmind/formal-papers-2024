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
public import Papers.arxiv_2401_03265.Semantics

import Mathlib.Order.Zorn

/-!
# Hilbert-Style Examples, Analytic Classical System $\mathsf{R}_{\mathbf{CL}}$, and Monadicity

Formalization of Section 3 (`hilbert-style-systems-intro.tex`) of Vitor Greati, Sérgio Marcelino,
and Umberto Rivieccio, *Finite Hilbert systems for Weak Kleene logics* (`arXiv:2401.03265`):

1. **Classical $\textsc{Set-Fmla}$ Hilbert calculus $\mathcal{H}_{\mathbf{CL}}$**:
   the four-schema system in signature $\Sigma_{\to\neg}$, soundness for the classical two-valued
   matrix, and the five-step linear proof witnessing $\varnothing \vdash_{\mathcal{H}_{\mathbf{CL}}}
   p \to p$ (`example:proofs-in-cl-setfmla`).
2. **Analytic classical $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbf{CL}}$**:
   the eight-schema system in signature $\Sigma_{\land\lor\neg}$, soundness, graphical derivation
   trees witnessing $\varnothing \rhd_{\mathsf{R}_{\mathbf{CL}}} p \to p$ and
   $\neg(p \land q) \rhd_{\mathsf{R}_{\mathbf{CL}}} \neg p, \neg q$
   (`ex:derivations-classical`), bounded Zorn completeness, and analyticity (`IsAnalytic`).
3. **Caleiro–Marcelino finite monadic axiomatization & monadicity of $\mathbf{PWK}$ and
   $\mathbf{BK}$**: instantiation of `LogicalMatrix.exists_finite_thetaAnalytic_calculus`
   (`fact:axiomat-monadic-matrices`), separation and monadicity of $\mathbb{M}_{\mathbf{PWK}}$
   and $\mathbb{M}_{\mathbf{BK}}$ for $\Theta = \{p, \neg p\}$ (`fact:bk-pwk-monadic`), and
   concrete instantiations of the Caleiro–Marcelino calculus on both matrices.

## Main declarations

- `WeakKleene.hCl`, `WeakKleene.hCl_sound`, `WeakKleene.hCl_id_seq`, `WeakKleene.hCl_id_provable`.
- `WeakKleene.rCl`, `WeakKleene.rClFig2ImpRefl`, `WeakKleene.rClFig2Demorgan`,
  `WeakKleene.rCl_isAnalytic`, `WeakKleene.rCl_setSetProvable_eq_clMat`.
- `WeakKleene.exists_partition_of_not_setSetProvableIn`.
- `WeakKleene.axiomat_monadic_matrices`, `WeakKleene.thetaPwkBk`,
  `WeakKleene.pwkMat_separates_thetaPwkBk`, `WeakKleene.bkMat_separates_thetaPwkBk`,
  `WeakKleene.pwkMat_and_bkMat_monadic`.

## Source correspondence

- `hilbert-style-systems-intro.tex` (`arXiv:2401.03265`):
  - Example `\label{example:proofs-in-cl-setfmla}`.
  - Example `\label{ex:derivations-classical}` and Figure `\label{fig:proofs-in-cl-setset}`.
  - Theorem `\label{fact:axiomat-monadic-matrices}`.
  - Lemma `\label{fact:bk-pwk-monadic}`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

/-! ### Classical Set-Fmla Calculus $\mathcal{H}_{\mathbf{CL}}$ (`example:proofs-in-cl-setfmla`) -/

section ClassicalSetFmla

/-- Binary connective symbol of the implicational-negation signature $\Sigma_{\to\neg}$. -/
inductive ImpNegBinOp : Type
  /-- Implication $\to$. -/
  | imp : ImpNegBinOp
  deriving DecidableEq

/-- Unary connective symbol of the implicational-negation signature $\Sigma_{\to\neg}$. -/
inductive ImpNegUnOp : Type
  /-- Negation $\neg$. -/
  | neg : ImpNegUnOp
  deriving DecidableEq

/-- The classical implicational-negation signature $\Sigma_{\to\neg} = \{\to, \neg\}$. -/
def sigImpNeg : Language.{0, 0} where
  Functions
    | 2 => ImpNegBinOp
    | 1 => ImpNegUnOp
    | _ => Empty
  Relations _ := Empty

/-- Canonical binary implication symbol in `sigImpNeg.Functions 2`. -/
def sigImpNeg.imp : sigImpNeg.Functions 2 := ImpNegBinOp.imp

/-- Canonical unary negation symbol in `sigImpNeg.Functions 1`. -/
def sigImpNeg.neg : sigImpNeg.Functions 1 := ImpNegUnOp.neg

/-- Implication formula $\varphi \to \psi$ in $\Sigma_{\to\neg}$. -/
def clImpTerm {α : Type*} (φ ψ : sigImpNeg.Term α) : sigImpNeg.Term α :=
  Term.func sigImpNeg.imp ![φ, ψ]

/-- Negation formula $\neg\varphi$ in $\Sigma_{\to\neg}$. -/
def clNotTerm {α : Type*} (φ : sigImpNeg.Term α) : sigImpNeg.Term α :=
  Term.func sigImpNeg.neg ![φ]

@[simp]
private theorem subst_var_impNeg {α β : Type*} (x : α) (σ : α → sigImpNeg.Term β) :
    (Term.var x).subst σ = σ x := rfl

@[simp, grind =]
theorem subst_clImpTerm {α β : Type*} (φ ψ : sigImpNeg.Term α) (σ : α → sigImpNeg.Term β) :
    (clImpTerm φ ψ).subst σ = clImpTerm (φ.subst σ) (ψ.subst σ) := by
  dsimp only [clImpTerm, Term.subst]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem subst_clNotTerm {α β : Type*} (φ : sigImpNeg.Term α) (σ : α → sigImpNeg.Term β) :
    (clNotTerm φ).subst σ = clNotTerm (φ.subst σ) := by
  dsimp only [clNotTerm, Term.subst]
  congr 1
  ext i
  fin_cases i
  rfl

/-- Classical two-valued $\Sigma_{\to\neg}$-algebra on `Bool`. -/
instance : sigImpNeg.Structure Bool where
  funMap := fun {n} f x ↦ match n, f with
    | 2, ImpNegBinOp.imp => (!(x 0)) || x 1
    | 1, ImpNegUnOp.neg => !(x 0)
    | 0, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

@[simp, grind =]
theorem realize_clImpTerm_bool {α : Type*} (φ ψ : sigImpNeg.Term α) (v : α → Bool) :
    (clImpTerm φ ψ).realize v = (!(φ.realize v) || ψ.realize v) := rfl

@[simp, grind =]
theorem realize_clNotTerm_bool {α : Type*} (φ : sigImpNeg.Term α) (v : α → Bool) :
    (clNotTerm φ).realize v = !(φ.realize v) := rfl

/-- Classical matrix $\langle \mathbf{B}_{\to\neg}, \{\mathbf{t}\} \rangle$ over
$\Sigma_{\to\neg}$. -/
def impNegBoolMat : LogicalMatrix sigImpNeg Bool where
  designated := {true}

@[simp, grind =]
theorem mem_impNegBoolMat_designated_iff (b : Bool) :
    b ∈ impNegBoolMat.designated ↔ b = true := Iff.rfl

section Rules

variable {P : Type*}

/-- Axiom schema $\mathcal{H}_{\mathbf{CL}1}$: $\varnothing / q \to (p \to q)$. -/
def hClRule1 (p q : P) : SetFmlaRule sigImpNeg P where
  premises := ∅
  conclusion := clImpTerm (Term.var q) (clImpTerm (Term.var p) (Term.var q))

/-- Axiom schema $\mathcal{H}_{\mathbf{CL}2}$:
$\varnothing / (p \to (q \to r)) \to ((p \to q) \to (p \to r))$. -/
def hClRule2 (p q r : P) : SetFmlaRule sigImpNeg P where
  premises := ∅
  conclusion :=
    clImpTerm
      (clImpTerm (Term.var p) (clImpTerm (Term.var q) (Term.var r)))
      (clImpTerm (clImpTerm (Term.var p) (Term.var q)) (clImpTerm (Term.var p) (Term.var r)))

/-- Axiom schema $\mathcal{H}_{\mathbf{CL}3}$:
$\varnothing / (\neg r \to \neg q) \to ((\neg r \to q) \to r)$. -/
def hClRule3 (q r : P) : SetFmlaRule sigImpNeg P where
  premises := ∅
  conclusion :=
    clImpTerm
      (clImpTerm (clNotTerm (Term.var r)) (clNotTerm (Term.var q)))
      (clImpTerm (clImpTerm (clNotTerm (Term.var r)) (Term.var q)) (Term.var r))

/-- Modus ponens rule schema $\mathcal{H}_{\mathbf{CL}4}$: $\{p, p \to q\} / q$. -/
def hClRule4 (p q : P) : SetFmlaRule sigImpNeg P where
  premises := {Term.var p, clImpTerm (Term.var p) (Term.var q)}
  conclusion := Term.var q

/-- The classical $\textsc{Set-Fmla}$ Hilbert calculus $\mathcal{H}_{\mathbf{CL}}$ in
$\Sigma_{\to\neg}$ (`hilbert-style-systems-intro.tex`, `example:proofs-in-cl-setfmla`). -/
def hCl (p q r : P) : SetFmlaCalculus sigImpNeg P where
  schemas := {hClRule1 p q, hClRule2 p q r, hClRule3 q r, hClRule4 p q}

/-- `hCl p q r` has finite premise sets (`IsFinitary`). -/
theorem hCl_isFinitary (p q r : P) : (hCl p q r).IsFinitary := by
  rintro s (rfl | rfl | rfl | rfl)
  · exact Set.finite_empty
  · exact Set.finite_empty
  · exact Set.finite_empty
  · exact (Set.finite_singleton _).insert _

/-- `hCl p q r` is presented by finitely many rule schemas. -/
theorem hCl_finite_schemas (p q r : P) : (hCl p q r).schemas.Finite := by
  simp only [hCl]
  exact ((Set.finite_singleton _).insert _).insert _ |>.insert _

/-- `hCl p q r` is sound for `impNegBoolMat`. -/
theorem hCl_soundForMatrix (p q r : P) : (hCl p q r).SoundForMatrix impNegBoolMat := by
  rintro s (rfl | rfl | rfl | rfl)
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v _
    simp only [hClRule1, mem_impNegBoolMat_designated_iff, realize_clImpTerm_bool,
      Term.realize_var]
    cases v q <;> cases v p <;> rfl
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v _
    simp only [hClRule2, mem_impNegBoolMat_designated_iff, realize_clImpTerm_bool,
      Term.realize_var]
    cases v p <;> cases v q <;> cases v r <;> rfl
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v _
    simp only [hClRule3, mem_impNegBoolMat_designated_iff, realize_clImpTerm_bool,
      realize_clNotTerm_bool, Term.realize_var]
    cases v q <;> cases v r <;> rfl
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v hv
    have hp := hv (Term.var p) (Set.mem_insert _ _)
    have hpq := hv (clImpTerm (Term.var p) (Term.var q))
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    dsimp only [hClRule4]
    simp only [mem_impNegBoolMat_designated_iff, Term.realize_var,
      realize_clImpTerm_bool] at hp hpq ⊢
    rw [hp, Bool.not_true, Bool.false_or] at hpq
    exact hpq

/-- Every consecution provable in $\mathcal{H}_{\mathbf{CL}}$ is classically valid. -/
theorem hCl_sound (p q r : P) {Γ : Set (sigImpNeg.Term P)} {φ : sigImpNeg.Term P}
    (hd : SetFmlaProvable (hCl p q r) Γ φ) : impNegBoolMat.setFmlaRel P Γ φ :=
  SetFmlaCalculus.sound (hCl_soundForMatrix p q r) hd

/-- Explicit five-step derivation sequence witnessing
$\varnothing \vdash_{\mathcal{H}_{\mathbf{CL}}} p \to p$ (`example:proofs-in-cl-setfmla`). -/
noncomputable def hClIdSeq (p q r : P) : List (SetFmlaStep sigImpNeg P) :=
  let _ := Classical.propDecidable
  let pp : sigImpNeg.Term P := clImpTerm (Term.var p) (Term.var p)
  let σ₁ : P → sigImpNeg.Term P := fun x ↦ if x = p then pp else Term.var p
  let σ₂ : P → sigImpNeg.Term P := fun x ↦ if x = q then pp else Term.var p
  let σ₃ : P → sigImpNeg.Term P := fun x ↦
    if x = p then clImpTerm (Term.var p) (clImpTerm pp (Term.var p))
    else clImpTerm (clImpTerm (Term.var p) pp) pp
  let σ₅ : P → sigImpNeg.Term P := fun x ↦ if x = p then clImpTerm (Term.var p) pp else pp
  [ .rule (hClRule2 p q r) σ₂,
    .rule (hClRule1 p q) σ₁,
    .rule (hClRule4 p q) σ₃,
    .rule (hClRule1 p q) (fun _ ↦ Term.var p),
    .rule (hClRule4 p q) σ₅ ]

/-- Validity of the five-step Hilbert proof `hClIdSeq` from empty premises. -/
theorem hCl_id_seq {p q r : P} (hpq : p ≠ q) (hqr : q ≠ r) :
    SetFmlaSeqValid (hCl p q r) ∅ (hClIdSeq p q r) ∧
      ∃ s ∈ hClIdSeq p q r, s.formula = clImpTerm (Term.var p) (Term.var p) := by
  classical
  have hvalid : SetFmlaSeqValid (hCl p q r) ∅ (hClIdSeq p q r) := by
    intro i hi
    dsimp only [hClIdSeq] at hi ⊢
    simp only [List.length_cons, List.length_nil] at hi
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h4 with rfl | rfl | rfl | rfl | rfl
    · refine ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), fun γ hγ ↦ ?_⟩
      exact False.elim (Set.notMem_empty γ hγ)
    · refine ⟨Set.mem_insert _ _, fun γ hγ ↦ ?_⟩
      exact False.elim (Set.notMem_empty γ hγ)
    · refine ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))), fun γ hγ ↦ ?_⟩
      simp only [hClRule4, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
      rcases hγ with rfl | rfl
      · refine ⟨1, by decide, ?_⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, SetFmlaStep.formula_rule,
          hClRule1, subst_clImpTerm, subst_var_impNeg, hpq.symm, ↓reduceIte]
      · refine ⟨0, by decide, ?_⟩
        simp only [List.getElem_cons_zero, SetFmlaStep.formula_rule,
          hClRule2, subst_clImpTerm, subst_var_impNeg, hpq, hpq.symm, hqr.symm, ↓reduceIte]
    · refine ⟨Set.mem_insert _ _, fun γ hγ ↦ ?_⟩
      exact False.elim (Set.notMem_empty γ hγ)
    · refine ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))), fun γ hγ ↦ ?_⟩
      simp only [hClRule4, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
      rcases hγ with rfl | rfl
      · refine ⟨3, by decide, ?_⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, SetFmlaStep.formula_rule,
          hClRule1, subst_clImpTerm, subst_var_impNeg, ↓reduceIte]
      · refine ⟨2, by decide, ?_⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, SetFmlaStep.formula_rule,
          hClRule4, subst_clImpTerm, subst_var_impNeg, hpq.symm, ↓reduceIte]
  refine ⟨hvalid, (hClIdSeq p q r)[4]'(by simp [hClIdSeq]),
    List.getElem_mem (by simp [hClIdSeq]), ?_⟩
  simp only [hClIdSeq, List.getElem_cons_succ, List.getElem_cons_zero, SetFmlaStep.formula_rule,
    hClRule4, subst_var_impNeg, hpq.symm, ↓reduceIte]

/-- Syntactic provability $\varnothing \vdash_{\mathcal{H}_{\mathbf{CL}}} p \to p$. -/
theorem hCl_id_provable {p q r : P} (hpq : p ≠ q) (hqr : q ≠ r) :
    SetFmlaProvable (hCl p q r) ∅ (clImpTerm (Term.var p) (Term.var p)) :=
  let ⟨hv, s, hs, heq⟩ := hCl_id_seq hpq hqr
  (setFmlaProvable_iff_exists_seq (hCl_isFinitary p q r)).mpr ⟨hClIdSeq p q r, hv, s, hs, heq⟩

end Rules

end ClassicalSetFmla

/-! ### Bounded Zorn Partition Helper for Finite Set-Set Calculi -/

section ZornHelper

/-- Generic bounded Zorn maximal non-provable partition extraction inside `S`: if `Γ ▷_R^S Δ`
fails in a finitary $\textsc{Set-Set}$ calculus `R`, there is a partition `(T, F)` of `S`
extending `(Γ, Δ)` that is closed under every rule schema `r ∈ R.schemas` whose conclusions land in
`S`. -/
theorem exists_partition_of_not_setSetProvableIn {L : Language.{0, 0}} {P : Type*}
    {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {S Γ Δ : Set (L.Term P)} (hΓS : Γ ⊆ S) (hΔS : Δ ⊆ S)
    (hnot : ¬ SetSetProvableIn R S Γ Δ) :
    ∃ T F : Set (L.Term P),
      Γ ⊆ T ∧ T ⊆ S ∧ Δ ⊆ F ∧ F ⊆ S ∧ T ∩ F = ∅ ∧ (∀ φ ∈ S, φ ∈ T ∨ φ ∈ F) ∧
      (∀ r ∈ R.schemas, ∀ σ : P → L.Term P,
        (∀ γ ∈ r.premises, γ.subst σ ∈ T) →
        (∀ δ ∈ r.conclusions, δ.subst σ ∈ S) →
        ∃ δ ∈ r.conclusions, δ.subst σ ∈ T) := by
  classical
  let Pairs := {p : Set (L.Term P) × Set (L.Term P) //
    Γ ⊆ p.1 ∧ p.1 ⊆ S ∧ Δ ⊆ p.2 ∧ p.2 ⊆ S ∧ ¬ SetSetProvableIn R S p.1 p.2}
  let rel : Pairs → Pairs → Prop := fun p q ↦ p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
  have hrel_trans : ∀ {a b c : Pairs}, rel a b → rel b c → rel a c :=
    fun hab hbc ↦ ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  have hchain : ∀ c : Set Pairs, IsChain rel c → ∃ ub : Pairs, ∀ p ∈ c, rel p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let T : Set (L.Term P) := ⋃ p ∈ c, p.1.1
      let F : Set (L.Term P) := ⋃ p ∈ c, p.1.2
      obtain ⟨p₀, hp₀⟩ := hne
      have hΓT : Γ ⊆ T := p₀.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.1) hp₀)
      have hTS : T ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.1
      have hΔF : Δ ⊆ F :=
        p₀.2.2.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.2) hp₀)
      have hFS : F ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.2.2.1
      have hTF : ¬ SetSetProvableIn R S T F := by
        rintro ⟨d⟩
        obtain ⟨T₀, F₀, hT₀, hF₀, ⟨d₀⟩⟩ := d.finitary hfin
        have hex_fin : ∀ (s : Finset (L.Term P)) (f : Pairs → Set (L.Term P)),
            (∀ p q, rel p q → f p ⊆ f q) → ↑s ⊆ ⋃ p ∈ c, f p →
            ∃ q ∈ c, ↑s ⊆ f q := by
          intro s f hmono hs
          induction s using Finset.induction_on with
          | empty => exact ⟨p₀, hp₀, by simp⟩
          | @insert a s' _ ih =>
            rw [Finset.coe_insert, Set.insert_subset_iff] at hs
            obtain ⟨q₁, hq₁c, hq₁sub⟩ := ih hs.2
            have ha_mem : a ∈ ⋃ p ∈ c, f p := hs.1
            simp only [Set.mem_iUnion, exists_prop] at ha_mem
            rcases ha_mem with ⟨q₂, hq₂c, haq₂⟩
            rcases hc.total hq₁c hq₂c with h12 | h21
            · refine ⟨q₂, hq₂c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨haq₂, hq₁sub.trans (hmono q₁ q₂ h12)⟩
            · refine ⟨q₁, hq₁c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨hmono q₂ q₁ h21 haq₂, hq₁sub⟩
        obtain ⟨q₁, hq₁c, hq₁sub⟩ := hex_fin T₀ (fun p ↦ p.1.1) (fun _ _ hpq ↦ hpq.1) hT₀
        obtain ⟨q₂, hq₂c, hq₂sub⟩ := hex_fin F₀ (fun p ↦ p.1.2) (fun _ _ hpq ↦ hpq.2) hF₀
        rcases hc.total hq₁c hq₂c with h12 | h21
        · exact q₂.2.2.2.2.2 ⟨d₀.weaken Set.Subset.rfl (hq₁sub.trans h12.1) hq₂sub⟩
        · exact q₁.2.2.2.2.2 ⟨d₀.weaken Set.Subset.rfl hq₁sub (hq₂sub.trans h21.2)⟩
      exact ⟨⟨(T, F), hΓT, hTS, hΔF, hFS, hTF⟩, fun p hp ↦
        ⟨Set.subset_biUnion_of_mem (u := fun q ↦ q.1.1) hp,
         Set.subset_biUnion_of_mem (u := fun q ↦ q.1.2) hp⟩⟩
    · refine ⟨⟨(Γ, Δ), Set.Subset.rfl, hΓS, Set.Subset.rfl, hΔS, hnot⟩, fun p hp ↦ ?_⟩
      exact False.elim (hne ⟨p, hp⟩)
  obtain ⟨⟨⟨T, F⟩, hΓT, hTS, hΔF, hFS, hnotTF⟩, hmax⟩ :=
    exists_maximal_of_chains_bounded (r := rel) hchain hrel_trans
  have hcomplete : ∀ φ ∈ S, φ ∈ T ∨ φ ∈ F := by
    intro φ hφS
    by_cases hT : SetSetProvableIn R S (insert φ T) F
    · by_cases hF : SetSetProvableIn R S T (insert φ F)
      · exact False.elim (hnotTF (SetSetProvableIn.cut hT hF))
      · right
        have hle : rel ⟨(T, F), hΓT, hTS, hΔF, hFS, hnotTF⟩
            ⟨(T, insert φ F), hΓT, hTS, hΔF.trans (Set.subset_insert φ F),
              Set.insert_subset hφS hFS, hF⟩ :=
          ⟨Set.Subset.rfl, Set.subset_insert φ F⟩
        exact (hmax _ hle).2 (Set.mem_insert φ F)
    · left
      have hle : rel ⟨(T, F), hΓT, hTS, hΔF, hFS, hnotTF⟩
          ⟨(insert φ T, F), hΓT.trans (Set.subset_insert φ T), Set.insert_subset hφS hTS,
            hΔF, hFS, hT⟩ :=
        ⟨Set.subset_insert φ T, Set.Subset.rfl⟩
      exact (hmax _ hle).1 (Set.mem_insert φ T)
  have hdisj : T ∩ F = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro φ ⟨hφT, hφF⟩
    exact hnotTF ⟨SetSetDerivIn.overlap ⟨φ, hφT, hφF⟩⟩
  refine ⟨T, F, hΓT, hTS, hΔF, hFS, hdisj, hcomplete, fun r hr σ hpre hconc ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  apply hnotTF
  refine ⟨SetSetDerivIn.step r σ hr hpre hconc fun δ hδ ↦ SetSetDerivIn.overlap ?_⟩
  have hF : δ.subst σ ∈ F := (hcomplete (δ.subst σ) (hconc δ hδ)).resolve_left (hnone δ hδ)
  exact ⟨δ.subst σ, Set.mem_insert _ _, hF⟩

end ZornHelper

/-! ### Classical Set-Set Calculus $\mathsf{R}_{\mathbf{CL}}$ (`ex:derivations-classical`) -/

section ClassicalSetSet

variable {P : Type*}

/-- Rule $\mathbf{CL}_1$: $\varnothing / \{p, \neg p\}$. -/
def rClRule1 (p : P) : SetSetRule sigInfec P where
  premises := ∅
  conclusions := {Term.var p, notTerm (Term.var p)}

/-- Rule $\mathbf{CL}_2$: $\{p, \neg p\} / \varnothing$ (discontinuation $\star$). -/
def rClRule2 (p : P) : SetSetRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var p)}
  conclusions := ∅

/-- Rule $\mathbf{CL}_3$: $\{p, q\} / \{p \land q\}$. -/
def rClRule3 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, Term.var q}
  conclusions := {andTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{CL}_4$: $\{p \land q\} / \{p\}$. -/
def rClRule4 (p q : P) : SetSetRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p}

/-- Rule $\mathbf{CL}_5$: $\{p \land q\} / \{q\}$. -/
def rClRule5 (p q : P) : SetSetRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var q}

/-- Rule $\mathbf{CL}_6$: $\{p\} / \{p \lor q\}$. -/
def rClRule6 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p}
  conclusions := {orTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{CL}_7$: $\{q\} / \{p \lor q\}$. -/
def rClRule7 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var q}
  conclusions := {orTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{CL}_8$: $\{p \lor q\} / \{p, q\}$. -/
def rClRule8 (p q : P) : SetSetRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p, Term.var q}

/-- The eight-schema classical $\textsc{Set-Set}$ Hilbert calculus $\mathsf{R}_{\mathbf{CL}}$
(`hilbert-style-systems-intro.tex`, `ex:derivations-classical`). -/
def rCl (p q : P) : SetSetCalculus sigInfec P where
  schemas :=
    {rClRule1 p, rClRule2 p, rClRule3 p q, rClRule4 p q,
      rClRule5 p q, rClRule6 p q, rClRule7 p q, rClRule8 p q}

/-- `rCl p q` is finitary. -/
theorem rCl_isFinitary (p q : P) : (rCl p q).IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨Set.finite_empty, (Set.finite_singleton _).insert _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_empty⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩

/-- `rCl p q` has finitely many schemas. -/
theorem rCl_finite_schemas (p q : P) : (rCl p q).schemas.Finite := by
  simp only [rCl]
  exact (((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _

/-- Soundness of `rCl p q` with respect to `clMat`. -/
theorem rCl_soundForMatrix (p q : P) : (rCl p q).SoundForMatrix clMat := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [LogicalMatrix.setSetRel_iff] <;> intro v hv
  · simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, mem_clMat_designated_iff, Term.realize_var, realize_notTerm_bool]
    cases v p <;> simp
  · have h1 := hv (Term.var p) (Set.mem_insert _ _)
    have h2 := hv (notTerm (Term.var p)) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [mem_clMat_designated_iff, Term.realize_var, realize_notTerm_bool] at h1 h2
    rw [h1] at h2
    cases h2
  · have h1 := hv (Term.var p) (Set.mem_insert _ _)
    have h2 := hv (Term.var q) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [mem_clMat_designated_iff, Term.realize_var] at h1 h2
    refine ⟨andTerm (Term.var p) (Term.var q), Set.mem_singleton _, ?_⟩
    simp only [mem_clMat_designated_iff, realize_andTerm_bool, Term.realize_var, h1, h2,
      Bool.and_self]
  · have h := hv (andTerm (Term.var p) (Term.var q)) (Set.mem_singleton _)
    simp only [mem_clMat_designated_iff, realize_andTerm_bool, Term.realize_var,
      Bool.and_eq_true] at h
    exact ⟨Term.var p, Set.mem_singleton _, h.1⟩
  · have h := hv (andTerm (Term.var p) (Term.var q)) (Set.mem_singleton _)
    simp only [mem_clMat_designated_iff, realize_andTerm_bool, Term.realize_var,
      Bool.and_eq_true] at h
    exact ⟨Term.var q, Set.mem_singleton _, h.2⟩
  · have h := hv (Term.var p) (Set.mem_singleton _)
    simp only [mem_clMat_designated_iff, Term.realize_var] at h
    refine ⟨orTerm (Term.var p) (Term.var q), Set.mem_singleton _, ?_⟩
    simp only [mem_clMat_designated_iff, realize_orTerm_bool, Term.realize_var, h, Bool.true_or]
  · have h := hv (Term.var q) (Set.mem_singleton _)
    simp only [mem_clMat_designated_iff, Term.realize_var] at h
    refine ⟨orTerm (Term.var p) (Term.var q), Set.mem_singleton _, ?_⟩
    simp only [mem_clMat_designated_iff, realize_orTerm_bool, Term.realize_var, h, Bool.or_true]
  · have h := hv (orTerm (Term.var p) (Term.var q)) (Set.mem_singleton _)
    simp only [mem_clMat_designated_iff, realize_orTerm_bool, Term.realize_var,
      Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨Term.var p, Set.mem_insert _ _, h1⟩
    · exact ⟨Term.var q, Set.mem_insert_of_mem _ (Set.mem_singleton _), h2⟩

/-- Explicit graphical derivation tree in `rCl p q` witnessing
$\varnothing \rhd_{\mathsf{R}_{\mathbf{CL}}} p \to p$ (`ex:derivations-classical`,
`fig:proofs-in-cl-setset`). -/
noncomputable def rClFig2ImpRefl {p q : P} (hpq : p ≠ q) :
    SetSetDerivIn (rCl p q)
      (Term.setSubtermClosure (∅ ∪ {impTerm (Term.var p) (Term.var p)}))
      ∅ {impTerm (Term.var p) (Term.var p)} := by
  classical
  let goal : sigInfec.Term P := impTerm (Term.var p) (Term.var p)
  let S := Term.setSubtermClosure (∅ ∪ {goal})
  have hgoal_eq : goal = orTerm (notTerm (Term.var p)) (Term.var p) := impTerm_eq _ _
  have hgoalS : goal ∈ S :=
    Term.subset_setSubtermClosure _ (Set.mem_union_right _ (Set.mem_singleton _))
  have hnotS : notTerm (Term.var p) ∈ S :=
    Term.isSubterm_mem_setSubtermClosure
      (isSubterm_orTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _))))
      (hgoal_eq ▸ hgoalS)
  have hpS : Term.var p ∈ S :=
    Term.isSubterm_mem_setSubtermClosure
      (isSubterm_orTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _))))
      (hgoal_eq ▸ hgoalS)
  refine SetSetDerivIn.step (rClRule1 p) Term.var
    (Set.mem_insert _ _) (fun _ h ↦ False.elim (Set.notMem_empty _ h))
    (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
  · simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl <;> simpa only [Term.subst_var, subst_notTerm] using
      by first | exact hpS | exact hnotS
  · simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    by_cases hδp : δ = Term.var p
    · subst hδp
      let σ7 : P → sigInfec.Term P := fun x ↦ if x = q then Term.var p else notTerm (Term.var p)
      have hσ7q : σ7 q = Term.var p := by simp only [σ7, ↓reduceIte]
      have hσ7p : σ7 p = notTerm (Term.var p) := by simp only [σ7, hpq, ↓reduceIte]
      refine SetSetDerivIn.step (rClRule7 p q) σ7
        (by simp only [rCl]; tauto) (fun γ hγ ↦ ?_) (fun δ' hδ' ↦ ?_) (fun δ' hδ' ↦ ?_)
      · simp only [rClRule7, Set.mem_singleton_iff] at hγ
        subst hγ
        simp only [Term.subst_var, subst_var_eq, hσ7q]
        exact Set.mem_insert _ _
      · simp only [rClRule7, Set.mem_singleton_iff] at hδ'
        subst hδ'
        simpa only [subst_orTerm, subst_var_eq, hσ7p, hσ7q, ← hgoal_eq] using hgoalS
      · simp only [rClRule7, Set.mem_singleton_iff] at hδ'
        subst hδ'
        refine SetSetDerivIn.overlap ⟨goal, ?_, Set.mem_singleton _⟩
        simp only [subst_orTerm, subst_var_eq, hσ7p, hσ7q, ← hgoal_eq,
          Set.mem_insert_iff, true_or]
    · have hδn : δ = notTerm (Term.var p) :=
        Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ).resolve_left hδp)
      subst hδn
      let σ6 : P → sigInfec.Term P := fun x ↦ if x = p then notTerm (Term.var p) else Term.var p
      have hσ6p : σ6 p = notTerm (Term.var p) := by simp only [σ6, ↓reduceIte]
      have hσ6q : σ6 q = Term.var p := by simp only [σ6, hpq.symm, ↓reduceIte]
      refine SetSetDerivIn.step (rClRule6 p q) σ6
        (by simp only [rCl]; tauto) (fun γ hγ ↦ ?_) (fun δ' hδ' ↦ ?_) (fun δ' hδ' ↦ ?_)
      · simp only [rClRule6, Set.mem_singleton_iff] at hγ
        subst hγ
        simp only [Term.subst_var, subst_var_eq, hσ6p]
        exact Set.mem_insert _ _
      · simp only [rClRule6, Set.mem_singleton_iff] at hδ'
        subst hδ'
        simpa only [subst_orTerm, subst_var_eq, hσ6p, hσ6q, ← hgoal_eq] using hgoalS
      · simp only [rClRule6, Set.mem_singleton_iff] at hδ'
        subst hδ'
        refine SetSetDerivIn.overlap ⟨goal, ?_, Set.mem_singleton _⟩
        simp only [subst_orTerm, subst_var_eq, hσ6p, hσ6q, ← hgoal_eq,
          Set.mem_insert_iff, true_or]

/-- Explicit graphical derivation tree in `rCl p q` witnessing
$\neg(p \land q) \rhd_{\mathsf{R}_{\mathbf{CL}}} \neg p, \neg q$
(`ex:derivations-classical`, `fig:proofs-in-cl-setset`). -/
noncomputable def rClFig2Demorgan {p q : P} :
    SetSetDerivIn (rCl p q)
      (Term.setSubtermClosure
        ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
          {notTerm (Term.var p), notTerm (Term.var q)}))
      {notTerm (andTerm (Term.var p) (Term.var q))}
      {notTerm (Term.var p), notTerm (Term.var q)} := by
  classical
  let nPQ : sigInfec.Term P := notTerm (andTerm (Term.var p) (Term.var q))
  let PQ : sigInfec.Term P := andTerm (Term.var p) (Term.var q)
  let Γ : Set (sigInfec.Term P) := {nPQ}
  let Δ : Set (sigInfec.Term P) := {notTerm (Term.var p), notTerm (Term.var q)}
  let S := Term.setSubtermClosure (Γ ∪ Δ)
  have hnPQS : nPQ ∈ S :=
    Term.subset_setSubtermClosure _ (Set.mem_union_left _ (Set.mem_singleton _))
  have hPQS : PQ ∈ S :=
    Term.isSubterm_mem_setSubtermClosure
      (isSubterm_notTerm_iff.mpr (Or.inr (Term.isSubterm_refl _))) hnPQS
  have hpS : Term.var p ∈ S :=
    Term.isSubterm_mem_setSubtermClosure
      (isSubterm_andTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _)))) hPQS
  have hqS : Term.var q ∈ S :=
    Term.isSubterm_mem_setSubtermClosure
      (isSubterm_andTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _)))) hPQS
  have hnotpS : notTerm (Term.var p) ∈ S :=
    Term.subset_setSubtermClosure _ (Set.mem_union_right _ (Set.mem_insert _ _))
  have hnotqS : notTerm (Term.var q) ∈ S :=
    Term.subset_setSubtermClosure _
      (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine SetSetDerivIn.step (rClRule1 p) Term.var
    (Set.mem_insert _ _) (fun _ h ↦ False.elim (Set.notMem_empty _ h))
    (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
  · simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl <;> simpa only [Term.subst_var, subst_notTerm] using
      by first | exact hpS | exact hnotpS
  · simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    by_cases hδp : δ = Term.var p
    · subst hδp
      let σq : P → sigInfec.Term P := fun _ ↦ Term.var q
      refine SetSetDerivIn.step (rClRule1 p) σq
        (Set.mem_insert _ _) (fun _ h ↦ False.elim (Set.notMem_empty _ h))
        (fun δ' hδ' ↦ ?_) (fun δ' hδ' ↦ ?_)
      · simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ'
        rcases hδ' with rfl | rfl <;> simpa only [Term.subst_var, subst_notTerm, subst_var_eq] using
          by first | exact hqS | exact hnotqS
      · simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ'
        by_cases hδ'p : δ' = Term.var p
        · subst hδ'p
          refine SetSetDerivIn.stepBase (rClRule3 p q) (by simp only [rCl]; tauto)
            (fun γ hγ ↦ ?_) (fun δ₂ hδ₂ ↦ ?_) (fun δ₂ hδ₂ ↦ ?_)
          · simp only [rClRule3, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
            rcases hγ with rfl | rfl <;>
              simp only [Term.subst_var, subst_var_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
                σq] <;> tauto
          · simp only [rClRule3, Set.mem_singleton_iff] at hδ₂
            subst hδ₂
            exact hPQS
          · simp only [rClRule3, Set.mem_singleton_iff] at hδ₂
            subst hδ₂
            refine SetSetDerivIn.discont (rClRule2 p) (fun _ ↦ PQ)
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (fun γ hγ ↦ ?_) rfl
            simp only [rClRule2, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
            rcases hγ with rfl | rfl
            · exact Set.mem_insert _ _
            · simp only [subst_notTerm, subst_var_eq, Set.mem_insert_iff, Set.mem_singleton_iff, PQ]
              tauto
        · have hδ'n : δ' = notTerm (Term.var p) :=
            Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ').resolve_left hδ'p)
          subst hδ'n
          refine SetSetDerivIn.overlap ⟨notTerm (Term.var q), ?_,
            Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
          simp only [subst_notTerm, subst_var_eq, σq]
          exact Set.mem_insert _ _
    · have hδn : δ = notTerm (Term.var p) :=
        Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ).resolve_left hδp)
      subst hδn
      refine SetSetDerivIn.overlap ⟨notTerm (Term.var p), ?_, Set.mem_insert _ _⟩
      simp only [Term.subst_var]
      exact Set.mem_insert _ _

/-- Analytic completeness of `rCl p q` inside `Term.setSubtermClosure (Γ ∪ Δ)`. -/
theorem rCl_provableIn_subterm_of_clMat {p q : P} (hpq : p ≠ q)
    {Γ Δ : Set (sigInfec.Term P)} (hM : clMat.setSetRel P Γ Δ) :
    SetSetProvableIn (rCl p q) (Term.setSubtermClosure (Γ ∪ Δ)) Γ Δ := by
  classical
  let S := Term.setSubtermClosure (Γ ∪ Δ)
  have hΓS : Γ ⊆ S :=
    Set.subset_union_left.trans (Term.subset_setSubtermClosure (Γ ∪ Δ))
  have hΔS : Δ ⊆ S :=
    Set.subset_union_right.trans (Term.subset_setSubtermClosure (Γ ∪ Δ))
  by_contra hnot
  obtain ⟨T, F, hΓT, _, hΔF, _, hdisj, hcomp, hclosed⟩ :=
    exists_partition_of_not_setSetProvableIn (rCl_isFinitary p q) hΓS hΔS hnot
  have hnotTF : ∀ {φ : sigInfec.Term P}, φ ∈ S → φ ∉ T → φ ∈ F := fun hφS hnT ↦
    (hcomp _ hφS).resolve_left hnT
  have hnot_mem : ∀ {φ : sigInfec.Term P}, φ ∈ T → φ ∈ F → False := fun hT hF ↦
    Set.notMem_empty _ (hdisj ▸ (Set.mem_inter hT hF))
  let v : P → Bool := fun x ↦ if Term.var x ∈ T then true else false
  have hv_iff : ∀ φ : sigInfec.Term P, φ ∈ S → (φ.realize v = true ↔ φ ∈ T) := by
    intro φ
    induction φ using sigInfec_term_ind with
    | var x =>
      intro _
      simp only [Term.realize_var, v]
      by_cases hx : Term.var x ∈ T <;> simp [hx]
    | not φ ih =>
      intro hφS
      have hsubS : φ ∈ S := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_notTerm_iff.mpr (Or.inr (Term.isSubterm_refl _))) hφS
      rw [realize_notTerm_bool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih hsubS]
      constructor
      · intro hnT
        rcases hclosed (rClRule1 p) (Set.mem_insert _ _) (fun _ ↦ φ)
          (fun _ h ↦ False.elim (Set.notMem_empty _ h))
          (fun δ hδ ↦ by
            simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
            rcases hδ with rfl | rfl <;> simpa only [subst_var_eq, subst_notTerm] using
              by first | exact hsubS | exact hφS) with ⟨δ, hδ, hδT⟩
        simp only [rClRule1, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
        rcases hδ with rfl | rfl
        · exact False.elim (hnT (by simpa only [subst_var_eq] using hδT))
        · simpa only [subst_notTerm, subst_var_eq] using hδT
      · intro hnT' hφT
        rcases hclosed (rClRule2 p) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (fun _ ↦ φ)
          (fun γ hγ ↦ by
            simp only [rClRule2, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
            rcases hγ with rfl | rfl <;> simpa only [subst_var_eq, subst_notTerm] using
              by first | exact hφT | exact hnT')
          (fun _ h ↦ False.elim (Set.notMem_empty _ h)) with ⟨δ, hδ, _⟩
        exact Set.notMem_empty _ hδ
    | and φ ψ ihφ ihψ =>
      intro hφS
      have hφ_sub : φ ∈ S := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_andTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _)))) hφS
      have hψ_sub : ψ ∈ S := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_andTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _)))) hφS
      let σ : P → sigInfec.Term P := fun x ↦ if x = p then φ else ψ
      have hσp : σ p = φ := by simp only [σ, ↓reduceIte]
      have hσq : σ q = ψ := by simp only [σ, hpq.symm, ↓reduceIte]
      rw [realize_andTerm_bool, Bool.and_eq_true, ihφ hφ_sub, ihψ hψ_sub]
      constructor
      · rintro ⟨hφT, hψT⟩
        rcases hclosed (rClRule3 p q) (by simp only [rCl]; tauto) σ
          (fun γ hγ ↦ by
            simp only [rClRule3, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
            rcases hγ with rfl | rfl <;> simpa only [subst_var_eq, hσp, hσq] using
              by first | exact hφT | exact hψT)
          (fun δ hδ ↦ by
            simp only [rClRule3, Set.mem_singleton_iff] at hδ
            subst hδ
            simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using hφS) with ⟨δ, hδ, hδT⟩
        rw [Set.mem_singleton_iff.mp hδ] at hδT
        simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using hδT
      · intro handT
        constructor
        · rcases hclosed (rClRule4 p q) (by simp only [rCl]; tauto) σ
            (fun γ hγ ↦ by
              rw [Set.mem_singleton_iff.mp hγ]
              simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using handT)
            (fun δ hδ ↦ by
              rw [Set.mem_singleton_iff.mp hδ]
              simpa only [subst_var_eq, hσp] using hφ_sub) with ⟨δ, hδ, hδT⟩
          rw [Set.mem_singleton_iff.mp hδ] at hδT
          simpa only [subst_var_eq, hσp] using hδT
        · rcases hclosed (rClRule5 p q) (by simp only [rCl]; tauto) σ
            (fun γ hγ ↦ by
              rw [Set.mem_singleton_iff.mp hγ]
              simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using handT)
            (fun δ hδ ↦ by
              rw [Set.mem_singleton_iff.mp hδ]
              simpa only [subst_var_eq, hσq] using hψ_sub) with ⟨δ, hδ, hδT⟩
          rw [Set.mem_singleton_iff.mp hδ] at hδT
          simpa only [subst_var_eq, hσq] using hδT
    | or φ ψ ihφ ihψ =>
      intro hφS
      have hφ_sub : φ ∈ S := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_orTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _)))) hφS
      have hψ_sub : ψ ∈ S := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_orTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _)))) hφS
      let σ : P → sigInfec.Term P := fun x ↦ if x = p then φ else ψ
      have hσp : σ p = φ := by simp only [σ, ↓reduceIte]
      have hσq : σ q = ψ := by simp only [σ, hpq.symm, ↓reduceIte]
      rw [realize_orTerm_bool, Bool.or_eq_true, ihφ hφ_sub, ihψ hψ_sub]
      constructor
      · rintro (hφT | hψT)
        · rcases hclosed (rClRule6 p q) (by simp only [rCl]; tauto) σ
            (fun γ hγ ↦ by
              rw [Set.mem_singleton_iff.mp hγ]
              simpa only [subst_var_eq, hσp] using hφT)
            (fun δ hδ ↦ by
              rw [Set.mem_singleton_iff.mp hδ]
              simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hφS) with ⟨δ, hδ, hδT⟩
          rw [Set.mem_singleton_iff.mp hδ] at hδT
          simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hδT
        · rcases hclosed (rClRule7 p q) (by simp only [rCl]; tauto) σ
            (fun γ hγ ↦ by
              rw [Set.mem_singleton_iff.mp hγ]
              simpa only [subst_var_eq, hσq] using hψT)
            (fun δ hδ ↦ by
              rw [Set.mem_singleton_iff.mp hδ]
              simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hφS) with ⟨δ, hδ, hδT⟩
          rw [Set.mem_singleton_iff.mp hδ] at hδT
          simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hδT
      · intro horT
        rcases hclosed (rClRule8 p q) (by simp only [rCl]; tauto) σ
          (fun γ hγ ↦ by
            rw [Set.mem_singleton_iff.mp hγ]
            simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using horT)
          (fun δ hδ ↦ by
            simp only [rClRule8, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
            rcases hδ with rfl | rfl <;> simpa only [subst_var_eq, hσp, hσq] using
              by first | exact hφ_sub | exact hψ_sub) with ⟨δ, hδ, hδT⟩
        simp only [rClRule8, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
        rcases hδ with rfl | rfl
        · exact Or.inl (by simpa only [subst_var_eq, hσp] using hδT)
        · exact Or.inr (by simpa only [subst_var_eq, hσq] using hδT)
  rw [LogicalMatrix.setSetRel_iff] at hM
  obtain ⟨δ, hδΔ, hδD⟩ := hM v fun γ hγ ↦
    (mem_clMat_designated_iff _).mpr ((hv_iff γ (hΓS hγ)).mpr (hΓT hγ))
  have hδT : δ ∈ T := (hv_iff δ (hΔS hδΔ)).mp ((mem_clMat_designated_iff _).mp hδD)
  exact hnot_mem hδT (hΔF hδΔ)

/-- **Analyticity and Completeness of $\mathsf{R}_{\mathbf{CL}}$**
(`hilbert-style-systems-intro.tex`): `rCl p q` is $\varnothing$-analytic
(`IsAnalytic`) and axiomatizes `clMat.setSetRel P`. -/
theorem rCl_isAnalytic_and_complete {p q : P} (hpq : p ≠ q) :
    (rCl p q).IsAnalytic ∧ SetSetProvable (rCl p q) = clMat.setSetRel P := by
  have hcomp : SetSetProvable (rCl p q) = clMat.setSetRel P := by
    ext Γ Δ
    constructor
    · exact SetSetCalculus.sound (rCl_soundForMatrix p q)
    · intro hM
      obtain ⟨d⟩ := rCl_provableIn_subterm_of_clMat hpq hM
      exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩
  refine ⟨?_, hcomp⟩
  intro Γ Δ hprov
  have hM : clMat.setSetRel P Γ Δ := hcomp ▸ hprov
  obtain ⟨d⟩ := rCl_provableIn_subterm_of_clMat hpq hM
  refine ⟨d.weaken (fun φ hφ ↦ ?_) Set.Subset.rfl Set.Subset.rfl⟩
  exact Term.setSubtermClosure_subset_sepSubtermClosure ∅ (Γ ∪ Δ) hφ

/-- Analyticity of `rCl p q`. -/
theorem rCl_isAnalytic {p q : P} (hpq : p ≠ q) : (rCl p q).IsAnalytic :=
  (rCl_isAnalytic_and_complete hpq).1

/-- Completeness equation `SetSetProvable (rCl p q) = clMat.setSetRel P`. -/
theorem rCl_setSetProvable_eq_clMat {p q : P} (hpq : p ≠ q) :
    SetSetProvable (rCl p q) = clMat.setSetRel P :=
  (rCl_isAnalytic_and_complete hpq).2

end ClassicalSetSet

/-! ### Finite Monadic Matrix Axiomatization & Monadicity of PWK and BK -/

section MonadicityResults

/-- **Caleiro–Marcelino Axiomatization of Finite Monadic Matrices**
(`hilbert-style-systems-intro.tex`, `fact:axiomat-monadic-matrices`):
for every finite monadic logical matrix `M` over a signature with finitely many function symbols,
`M.setSetRel P` is axiomatized by a finite `Θ`-analytic $\textsc{Set-Set}$ calculus where `Θ`
separates `M`. -/
theorem axiomat_monadic_matrices {L : Language.{0, 0}} {A : Type*} [L.Structure A] [Nonempty A]
    [Finite (Σ n, L.Functions n)] [Finite A]
    (M : LogicalMatrix L A) (hmon : M.IsMonadic) (P : Type*) [Infinite P] :
    ∃ (Θ : Set (L.Term Unit)) (R : SetSetCalculus L P),
      Θ.Finite ∧ M.Separates Θ ∧ R.schemas.Finite ∧ R.IsFinitary ∧
        R.IsThetaAnalytic Θ ∧ SetSetProvable R = M.setSetRel P :=
  LogicalMatrix.exists_finite_thetaAnalytic_calculus M hmon P

/-- Explicit $\Theta$-indexed Caleiro–Marcelino axiomatization when a finite separator set `Θ`
for `M` is already specified. -/
theorem caleiroMarcelino_axiomatizes_of_finite_separators {L : Language.{0, 0}} {A : Type*}
    [L.Structure A] [Nonempty A] [Finite (Σ n, L.Functions n)] [Finite A]
    {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)} (hΘ : Θ.Finite) (hsep : M.Separates Θ)
    (P : Type*) [Infinite P] :
    (caleiroMarcelinoCalculus M Θ P).schemas.Finite ∧
      (caleiroMarcelinoCalculus M Θ P).IsFinitary ∧
      (caleiroMarcelinoCalculus M Θ P).IsThetaAnalytic Θ ∧
      SetSetProvable (caleiroMarcelinoCalculus M Θ P) = M.setSetRel P := by
  refine ⟨caleiroMarcelinoCalculus.finite_schemas hΘ P,
    caleiroMarcelinoCalculus.isFinitary hΘ P,
    caleiroMarcelinoCalculus.isThetaAnalytic hΘ hsep P, ?_⟩
  ext Γ Δ
  exact caleiroMarcelinoCalculus.setSetProvable_iff_setSetRel hΘ hsep P Γ Δ

/-- The two-element unary separator set $\Theta := \{p, \neg p\}$ for $\mathbb{M}_{\mathbf{PWK}}$
and $\mathbb{M}_{\mathbf{BK}}$ (`hilbert-style-systems-intro.tex`, `fact:bk-pwk-monadic`). -/
def thetaPwkBk : Set (sigInfec.Term Unit) :=
  {Term.var (), notTerm (Term.var ())}

/-- Definitional expansion of `thetaPwkBk`. -/
theorem thetaPwkBk_def : thetaPwkBk = {Term.var (), notTerm (Term.var ())} := rfl

/-- Membership characterization for `thetaPwkBk`. -/
@[simp, grind =]
theorem mem_thetaPwkBk_iff (θ : sigInfec.Term Unit) :
    θ ∈ thetaPwkBk ↔ θ = Term.var () ∨ θ = notTerm (Term.var ()) := Iff.rfl

/-- `thetaPwkBk` is finite. -/
theorem thetaPwkBk_finite : thetaPwkBk.Finite :=
  (Set.finite_singleton _).insert _

/-- Eliminating the identity variable from `sepSubtermClosure thetaPwkBk`. -/
theorem sepSubtermClosure_thetaPwkBk_eq {α : Type*} (Γ : Set (sigInfec.Term α)) :
    Term.sepSubtermClosure thetaPwkBk Γ =
      Term.sepSubtermClosure {notTerm (Term.var ())} Γ := by
  rw [thetaPwkBk_def]
  exact Term.sepSubtermClosure_insert_var _ Γ

/-- `thetaPwkBk` separates `pwkMat` (`fact:bk-pwk-monadic`). -/
theorem pwkMat_separates_thetaPwkBk : pwkMat.Separates thetaPwkBk := by
  intro x y hne
  simp only [LogicalMatrix.isSeparator_iff_not_iff]
  cases x <;> cases y
  · exact absurd rfl hne
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_pwkMat_designated_iff]; decide⟩
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_pwkMat_designated_iff]; decide⟩
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_pwkMat_designated_iff]; decide⟩
  · exact absurd rfl hne
  · exact ⟨notTerm (Term.var ()), mem_thetaPwkBk_iff _ |>.mpr (Or.inr rfl), by
      simp only [realize_notTerm_wk, Term.realize_var, WeakKleeneVal.not_u,
        WeakKleeneVal.not_t, mem_pwkMat_designated_iff]; decide⟩
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_pwkMat_designated_iff]; decide⟩
  · exact ⟨notTerm (Term.var ()), mem_thetaPwkBk_iff _ |>.mpr (Or.inr rfl), by
      simp only [realize_notTerm_wk, Term.realize_var, WeakKleeneVal.not_u,
        WeakKleeneVal.not_t, mem_pwkMat_designated_iff]; decide⟩
  · exact absurd rfl hne

/-- `thetaPwkBk` separates `bkMat` (`fact:bk-pwk-monadic`). -/
theorem bkMat_separates_thetaPwkBk : bkMat.Separates thetaPwkBk := by
  intro x y hne
  simp only [LogicalMatrix.isSeparator_iff_not_iff]
  cases x <;> cases y
  · exact absurd rfl hne
  · exact ⟨notTerm (Term.var ()), mem_thetaPwkBk_iff _ |>.mpr (Or.inr rfl), by
      simp only [realize_notTerm_wk, Term.realize_var, WeakKleeneVal.not_f,
        WeakKleeneVal.not_u, mem_bkMat_designated_iff]; decide⟩
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_bkMat_designated_iff]; decide⟩
  · exact ⟨notTerm (Term.var ()), mem_thetaPwkBk_iff _ |>.mpr (Or.inr rfl), by
      simp only [realize_notTerm_wk, Term.realize_var, WeakKleeneVal.not_f,
        WeakKleeneVal.not_u, mem_bkMat_designated_iff]; decide⟩
  · exact absurd rfl hne
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_bkMat_designated_iff]; decide⟩
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_bkMat_designated_iff]; decide⟩
  · exact ⟨Term.var (), mem_thetaPwkBk_iff _ |>.mpr (Or.inl rfl), by
      simp only [Term.realize_var, mem_bkMat_designated_iff]; decide⟩
  · exact absurd rfl hne

/-- **Monadicity of $\mathbb{M}_{\mathbf{PWK}}$ and $\mathbb{M}_{\mathbf{BK}}$**
(`hilbert-style-systems-intro.tex`, `fact:bk-pwk-monadic`): both matrices are monadic with
separator set $\Theta = \{p, \neg p\}$. -/
theorem pwkMat_and_bkMat_monadic :
    pwkMat.Separates thetaPwkBk ∧ pwkMat.IsMonadic ∧
      bkMat.Separates thetaPwkBk ∧ bkMat.IsMonadic :=
  ⟨pwkMat_separates_thetaPwkBk, pwkMat_separates_thetaPwkBk.isMonadic,
    bkMat_separates_thetaPwkBk, bkMat_separates_thetaPwkBk.isMonadic⟩

/-- Concrete Caleiro–Marcelino finite $\Theta$-analytic axiomatization instantiated on
$\mathbb{M}_{\mathbf{PWK}}$ and $\mathbb{M}_{\mathbf{BK}}$ with $\Theta = \{p, \neg p\}$. -/
theorem caleiroMarcelino_pwkMat_and_bkMat (P : Type*) [Infinite P] :
    ((caleiroMarcelinoCalculus pwkMat thetaPwkBk P).schemas.Finite ∧
      (caleiroMarcelinoCalculus pwkMat thetaPwkBk P).IsThetaAnalytic thetaPwkBk ∧
      SetSetProvable (caleiroMarcelinoCalculus pwkMat thetaPwkBk P) = pwkMat.setSetRel P) ∧
    ((caleiroMarcelinoCalculus bkMat thetaPwkBk P).schemas.Finite ∧
      (caleiroMarcelinoCalculus bkMat thetaPwkBk P).IsThetaAnalytic thetaPwkBk ∧
      SetSetProvable (caleiroMarcelinoCalculus bkMat thetaPwkBk P) = bkMat.setSetRel P) := by
  have h1 := caleiroMarcelino_axiomatizes_of_finite_separators
    thetaPwkBk_finite pwkMat_separates_thetaPwkBk P
  have h2 := caleiroMarcelino_axiomatizes_of_finite_separators
    thetaPwkBk_finite bkMat_separates_thetaPwkBk P
  exact ⟨⟨h1.1, h1.2.2.1, h1.2.2.2⟩, ⟨h2.1, h2.2.2.1, h2.2.2.2⟩⟩

end MonadicityResults

end WeakKleene
