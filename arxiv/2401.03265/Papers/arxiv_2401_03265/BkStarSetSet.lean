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
public import Papers.arxiv_2401_03265.Examples
public import Papers.arxiv_2401_03265.BkSetSet

/-!
# Failure of Connective Disjunction/Deduction and Calculus $\mathsf{R}_{\mathbf{BK}\star}$

Formalization of the intermediate $\textsc{Set-Set}$ bridge in Section 5 (`bk.tex`) of Vitor Greati,
Sérgio Marcelino, and Umberto Rivieccio, *Finite Hilbert systems for Weak Kleene logics*
(`arXiv:2401.03265`):

1. **Failure of definable disjunction and deduction connectives in $\mathbf{BK}$**
   (`fact:no-disj-no-ded-theo`): no binary schema $C(p, q)$ satisfies Shoesmith–Smiley's `(disj)`
   or `(ded)` condition with respect to $\vdash_{\mathbf{BK}}$.
2. **Semi-single-conclusion calculus $\mathsf{R}_{\mathbf{BK}\star}$**: replacing rules
   $\mathbf{BK}^{\rhd}_8, \mathbf{BK}^{\rhd}_9, \mathbf{BK}^{\rhd}_{15}, \mathbf{BK}^{\rhd}_{16}$
   by $\mathbf{BK}_{8\star}, \mathbf{BK}_{9\star}, \mathbf{BK}_{15\star}, \mathbf{BK}_{16\star}$
   preserves soundness and the induced $\textsc{Set-Set}$ logic
   ($\rhd_{\mathsf{R}_{\mathbf{BK}\star}} = \rhd_{\mathsf{R}_{\mathbf{BK}}} = \rhd_{\mathbf{BK}}$).
3. **De Morgan derivation example and failure of $\{p, \neg p\}$-analyticity**: an explicit
   $\mathsf{R}_{\mathbf{BK}\star}$-derivation tree witnessing
   $\neg(p \land q) \rhd_{\mathsf{R}_{\mathbf{BK}\star}} \neg p \lor \neg q$ (`ex:demorgan`) and
   proof that $\mathsf{R}_{\mathbf{BK}\star}$ is not $\{p, \neg p\}$-analytic.

## Main declarations

- `WeakKleene.bk_not_disj_weaken`, `WeakKleene.bk_not_hasDisjProp`,
  `WeakKleene.bk_not_ded_intro`, `WeakKleene.bk_not_hasDedProp`, `WeakKleene.bk_no_disj_no_ded`.
- `WeakKleene.rBkStarRule8`, `WeakKleene.rBkStarRule9`, `WeakKleene.rBkStarRule15`,
  `WeakKleene.rBkStarRule16`, `WeakKleene.rBkStar`, `WeakKleene.rBkStar_schemas_def`,
  `WeakKleene.rBkStar_isFinitary`, `WeakKleene.rBkStar_finite_schemas`,
  `WeakKleene.rBkStar_soundForMatrix`, `WeakKleene.rBkStar_setSetProvable_eq_rBk`,
  `WeakKleene.rBkStar_setSetProvable_eq_bkMat`.
- `WeakKleene.rBkStarDemorganDeriv`, `WeakKleene.rBkStar_demorgan_provable`,
  `WeakKleene.not_rBkStar_isThetaAnalytic`.

## Source correspondence

- `bk.tex` (`arXiv:2401.03265`):
  - Proposition `\label{fact:no-disj-no-ded-theo}`.
  - Definition of $\mathsf{R}_{\mathbf{BK}\star}$ (`\mathbf{BK}_{8\star}`, `\mathbf{BK}_{9\star}`,
    `\mathbf{BK}_{15\star}`, `\mathbf{BK}_{16\star}`) and Proposition establishing
    $\rhd_{\mathsf{R}_{\mathbf{BK}}} = \rhd_{\mathsf{R}_{\mathbf{BK}\star}}$.
  - Example `\label{ex:demorgan}` and Remark on non-$\{p, \neg p\}$-analyticity of
    $\mathsf{R}_{\mathbf{BK}\star}$.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

/-! ### Failure of `(disj)` and `(ded)` in $\mathbf{BK}$ (`fact:no-disj-no-ded-theo`) -/

section NoDisjNoDed

variable {P : Type*}

private lemma mem_vars_applyBin_of_mem_fin2 (C : sigInfec.Term (Fin 2)) (A B : sigInfec.Term P) :
    ((0 : Fin 2) ∈ C.vars → ∀ x ∈ A.vars, x ∈ (C.applyBin A B).vars) ∧
      ((1 : Fin 2) ∈ C.vars → ∀ x ∈ B.vars, x ∈ (C.applyBin A B).vars) := by
  constructor
  · intro h0 x hx
    rw [Term.applyBin_def, Term.vars_subst, Set.mem_iUnion]
    refine ⟨0, ?_⟩
    rw [Set.mem_iUnion]
    exact ⟨h0, hx⟩
  · intro h1 x hx
    rw [Term.applyBin_def, Term.vars_subst, Set.mem_iUnion]
    refine ⟨1, ?_⟩
    rw [Set.mem_iUnion]
    exact ⟨h1, hx⟩

/-- **Failure of the disjunction property `(disj)` for $\mathbf{BK}$**
(`bk.tex`, `fact:no-disj-no-ded-theo` item 1): for every binary formula schema
`C : sigInfec.Term (Fin 2)`, there exist `Γ`, `φ`, `ψ`, `γ` with `Γ, C(φ, ψ) ⊢_BK γ` while
either `Γ, φ ⊬_BK γ` or `Γ, ψ ⊬_BK γ`. -/
theorem bk_not_disj_weaken [Nontrivial P] (C : sigInfec.Term (Fin 2)) :
    ∃ (Γ : Set (sigInfec.Term P)) (φ ψ γ : sigInfec.Term P),
      bkMat.setFmlaRel P (insert (C.applyBin φ ψ) Γ) γ ∧
        ¬ (bkMat.setFmlaRel P (insert φ Γ) γ ∧ bkMat.setFmlaRel P (insert ψ Γ) γ) := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let A : sigInfec.Term P := Term.var p
  let B : sigInfec.Term P := Term.var q
  let CAB : sigInfec.Term P := C.applyBin A B
  let χ : sigInfec.Term P := orTerm CAB (notTerm CAB)
  refine ⟨∅, A, B, χ, ?_, ?_⟩
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v hv
    have hCAB : CAB.realize v = .t :=
      (mem_bkMat_designated_iff _).mp (hv CAB (Set.mem_insert CAB ∅))
    simp only [χ, realize_orTerm_wk, realize_notTerm_wk, hCAB, WeakKleeneVal.not_t,
      WeakKleeneVal.or_t_f, mem_bkMat_designated_iff]
  · obtain ⟨i, hi⟩ := term_vars_nonempty C
    fin_cases i
    · refine fun ⟨_, hB⟩ ↦ ?_
      let v : P → WeakKleeneVal := fun x ↦ if x = q then .t else .u
      have hp_mem : p ∈ CAB.vars :=
        (mem_vars_applyBin_of_mem_fin2 C A B).1 hi p
          (by simp only [A, Term.vars_var, Set.mem_singleton_iff])
      have hv_p : v p = .u := by simp only [v, hpq, ↓reduceIte]
      have hCABu : CAB.realize v = .u := (realize_wk_eq_u_iff CAB v).mpr ⟨p, hp_mem, hv_p⟩
      have hχD := (LogicalMatrix.setFmlaRel_iff bkMat).mp hB v fun ξ hξ ↦ by
        rw [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hξ
        subst hξ
        simp only [B, Term.realize_var, mem_bkMat_designated_iff, v, ↓reduceIte]
      simp only [χ, realize_orTerm_wk, hCABu, WeakKleeneVal.or_u_left,
        mem_bkMat_designated_iff] at hχD
      cases hχD
    · refine fun ⟨hA, _⟩ ↦ ?_
      let v : P → WeakKleeneVal := fun x ↦ if x = p then .t else .u
      have hq_mem : q ∈ CAB.vars :=
        (mem_vars_applyBin_of_mem_fin2 C A B).2 hi q
          (by simp only [B, Term.vars_var, Set.mem_singleton_iff])
      have hv_q : v q = .u := by simp only [v, hpq.symm, ↓reduceIte]
      have hCABu : CAB.realize v = .u := (realize_wk_eq_u_iff CAB v).mpr ⟨q, hq_mem, hv_q⟩
      have hχD := (LogicalMatrix.setFmlaRel_iff bkMat).mp hA v fun ξ hξ ↦ by
        rw [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hξ
        subst hξ
        simp only [A, Term.realize_var, mem_bkMat_designated_iff, v, ↓reduceIte]
      simp only [χ, realize_orTerm_wk, hCABu, WeakKleeneVal.or_u_left,
        mem_bkMat_designated_iff] at hχD
      cases hχD

/-- No binary formula schema `C` satisfies `HasDisjProp C (bkMat.setFmlaRel P)` when `P` is
nontrivial (`bk.tex`, `fact:no-disj-no-ded-theo` item 1). -/
theorem bk_not_hasDisjProp [Nontrivial P] (C : sigInfec.Term (Fin 2)) :
    ¬ HasDisjProp C (bkMat.setFmlaRel P) := by
  intro hdisj
  obtain ⟨Γ, φ, ψ, γ, hC, hfail⟩ := bk_not_disj_weaken (P := P) C
  exact hfail ((hdisj Γ φ ψ γ).mpr hC)

/-- **Failure of the deduction theorem property `(ded)` for $\mathbf{BK}$**
(`bk.tex`, `fact:no-disj-no-ded-theo` item 2): for every binary formula schema
`C : sigInfec.Term (Fin 2)`, there exist `Γ`, `φ`, `ψ` with `Γ, φ ⊢_BK ψ` while
`Γ ⊬_BK C(φ, ψ)`. -/
theorem bk_not_ded_intro [Nonempty P] (C : sigInfec.Term (Fin 2)) :
    ∃ (Γ : Set (sigInfec.Term P)) (φ ψ : sigInfec.Term P),
      bkMat.setFmlaRel P (insert φ Γ) ψ ∧ ¬ bkMat.setFmlaRel P Γ (C.applyBin φ ψ) := by
  obtain ⟨a⟩ := ‹Nonempty P›
  let φ : sigInfec.Term P := Term.var a
  refine ⟨∅, φ, φ, ?_, ?_⟩
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v hv
    exact hv φ (Set.mem_insert φ ∅)
  · intro hC
    let v : P → WeakKleeneVal := fun _ ↦ .u
    have hCD := (LogicalMatrix.setFmlaRel_iff bkMat).mp hC v fun _ h ↦
      False.elim (Set.notMem_empty _ h)
    obtain ⟨x, hx⟩ := term_vars_nonempty (C.applyBin φ φ)
    have hu : (C.applyBin φ φ).realize v = .u := (realize_wk_eq_u_iff _ v).mpr ⟨x, hx, rfl⟩
    rw [hu, mem_bkMat_designated_iff] at hCD
    cases hCD

/-- No binary formula schema `C` satisfies `HasDedProp C (bkMat.setFmlaRel P)` when `P` is
nonempty (`bk.tex`, `fact:no-disj-no-ded-theo` item 2). -/
theorem bk_not_hasDedProp [Nonempty P] (C : sigInfec.Term (Fin 2)) :
    ¬ HasDedProp C (bkMat.setFmlaRel P) := by
  intro hded
  obtain ⟨Γ, φ, ψ, hψ, hfail⟩ := bk_not_ded_intro (P := P) C
  exact hfail ((hded Γ φ ψ).mp hψ)

/-- **Combined No-Disjunction / No-Deduction Theorem for $\mathbf{BK}$**
(`bk.tex`, `fact:no-disj-no-ded-theo`): no binary schema `C : sigInfec.Term (Fin 2)` satisfies
either `(disj)` or `(ded)` for `bkMat.setFmlaRel P`. -/
theorem bk_no_disj_no_ded [Nontrivial P] :
    (∀ C : sigInfec.Term (Fin 2), ¬ HasDisjProp C (bkMat.setFmlaRel P)) ∧
      (∀ C : sigInfec.Term (Fin 2), ¬ HasDedProp C (bkMat.setFmlaRel P)) :=
  ⟨fun C ↦ bk_not_hasDisjProp C, fun C ↦ bk_not_hasDedProp C⟩

end NoDisjNoDed

/-! ### Modified Set-Set Calculus $\mathsf{R}_{\mathbf{BK}\star}$ (`bk.tex`) -/

section BkStarSetSet

variable {P : Type*}

/-- Rule $\mathbf{BK}_{8\star}$: $\{\neg(p \land q)\} / \{\neg p \lor p\}$. -/
def rBkStarRule8 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (andTerm (Term.var p) (Term.var q))}
  conclusions := {orTerm (notTerm (Term.var p)) (Term.var p)}

/-- Rule $\mathbf{BK}_{9\star}$: $\{\neg(p \land q)\} / \{\neg q \lor q\}$. -/
def rBkStarRule9 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (andTerm (Term.var p) (Term.var q))}
  conclusions := {orTerm (notTerm (Term.var q)) (Term.var q)}

/-- Rule $\mathbf{BK}_{15\star}$: $\{p \lor q\} / \{p \lor \neg p\}$. -/
def rBkStarRule15 (p q : P) : SetSetRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusions := {orTerm (Term.var p) (notTerm (Term.var p))}

/-- Rule $\mathbf{BK}_{16\star}$: $\{p \lor q\} / \{q \lor \neg q\}$. -/
def rBkStarRule16 (p q : P) : SetSetRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusions := {orTerm (Term.var q) (notTerm (Term.var q))}

@[simp]
theorem rBkStarRule8_eq (p q : P) :
    rBkStarRule8 p q =
      ⟨{notTerm (andTerm (Term.var p) (Term.var q))},
        {orTerm (notTerm (Term.var p)) (Term.var p)}⟩ := rfl

@[simp]
theorem rBkStarRule9_eq (p q : P) :
    rBkStarRule9 p q =
      ⟨{notTerm (andTerm (Term.var p) (Term.var q))},
        {orTerm (notTerm (Term.var q)) (Term.var q)}⟩ := rfl

@[simp]
theorem rBkStarRule15_eq (p q : P) :
    rBkStarRule15 p q =
      ⟨{orTerm (Term.var p) (Term.var q)},
        {orTerm (Term.var p) (notTerm (Term.var p))}⟩ := rfl

@[simp]
theorem rBkStarRule16_eq (p q : P) :
    rBkStarRule16 p q =
      ⟨{orTerm (Term.var p) (Term.var q)},
        {orTerm (Term.var q) (notTerm (Term.var q))}⟩ := rfl

/-- The twenty-schema $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbf{BK}\star}$ (`bk.tex`),
obtained from `rBk p q` by replacing `rBkRule8, 9, 15, 16` with `rBkStarRule8, 9, 15, 16`. -/
def rBkStar (p q : P) : SetSetCalculus sigInfec P where
  schemas :=
    {rBkRule1 p, rBkRule2 p, rBkRule3 p, rBkRule4 p q, rBkRule5 p q,
      rBkRule6 p q, rBkRule7 p q, rBkStarRule8 p q, rBkStarRule9 p q, rBkRule10 p q,
      rBkRule11 p q, rBkRule12 p q, rBkRule13 p q, rBkRule14 p q, rBkStarRule15 p q,
      rBkStarRule16 p q, rBkRule17 p q, rBkRule18 p q, rBkRule19 p q, rBkRule20 p q}

/-- Definitional characterization of `(rBkStar p q).schemas`. -/
theorem rBkStar_schemas_def (p q : P) :
    (rBkStar p q).schemas =
      {rBkRule1 p, rBkRule2 p, rBkRule3 p, rBkRule4 p q, rBkRule5 p q,
        rBkRule6 p q, rBkRule7 p q, rBkStarRule8 p q, rBkStarRule9 p q, rBkRule10 p q,
        rBkRule11 p q, rBkRule12 p q, rBkRule13 p q, rBkRule14 p q, rBkStarRule15 p q,
        rBkStarRule16 p q, rBkRule17 p q, rBkRule18 p q, rBkRule19 p q, rBkRule20 p q} := rfl

/-- `rBkStar p q` is finitary. -/
theorem rBkStar_isFinitary (p q : P) : (rBkStar p q).IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_empty⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩

/-- `rBkStar p q` has finitely many rule schemas. -/
theorem rBkStar_finite_schemas (p q : P) : (rBkStar p q).schemas.Finite := by
  rw [rBkStar_schemas_def]
  exact (((((((((((((((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _

private lemma rBk_sound_single (p q : P) {r : SetSetRule sigInfec P}
    (hr : r ∈ (rBk p q).schemas) : bkMat.setSetRel P r.premises r.conclusions :=
  rBk_soundForMatrix p q r hr

/-- Soundness of `rBkStar p q` with respect to `bkMat`. -/
theorem rBkStar_soundForMatrix (p q : P) : (rBkStar p q).SoundForMatrix bkMat := by
  rw [SetSetCalculus.soundForMatrix_iff, rBkStar_schemas_def]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · rw [LogicalMatrix.setSetRel_iff, rBkStarRule8_eq]
    intro v hv
    have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_andTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · rw [LogicalMatrix.setSetRel_iff, rBkStarRule9_eq]
    intro v hv
    have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_andTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · rw [LogicalMatrix.setSetRel_iff, rBkStarRule15_eq]
    intro v hv
    have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · rw [LogicalMatrix.setSetRel_iff, rBkStarRule16_eq]
    intro v hv
    have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)
  · exact rBk_sound_single p q (by rw [rBk_schemas_def]; tauto)

private lemma setSetProvable_mono_of_derivable {L : Language.{0, 0}} {R₁ R₂ : SetSetCalculus L P}
    (hfin : R₂.IsFinitary)
    (hder : ∀ r ∈ R₁.schemas, SetSetProvable R₂ r.premises r.conclusions)
    {Γ Δ : Set (L.Term P)} (hd : SetSetProvable R₁ Γ Δ) :
    SetSetProvable R₂ Γ Δ := by
  have : IsSetSetLogic (SetSetProvable R₂) := SetSetCalculus.isSetSetLogic hfin
  rcases hd with ⟨d⟩
  induction d with
  | overlap h => exact SetSetProvable.overlap h
  | @step Γ Δ r σ hr hpre _ _ ih =>
    have hrule := SetSetProvable.dilution (SetSetProvable.subst σ (hder r hr))
      (by rintro _ ⟨γ, hγ, rfl⟩; exact hpre γ hγ) Set.Subset.rfl
    refine IsSetSetLogic.cut_set hrule ?_
    rintro χ ⟨δ, hδ, rfl⟩
    exact ih δ hδ

private lemma rBk_pair_or_provable {p q : P} (hpq : p ≠ q)
    (r_pair r_17 r_18 r_2 : SetSetRule sigInfec P)
    (hrp : r_pair ∈ (rBk p q).schemas) (hr17 : r_17 ∈ (rBk p q).schemas)
    (hr18 : r_18 ∈ (rBk p q).schemas) (hr2 : r_2 ∈ (rBk p q).schemas)
    (X Y Z : sigInfec.Term P) (hrp_eq : r_pair = ⟨{X}, {notTerm Y, Y}⟩)
    (hr2_eq : r_2 = ⟨{Term.var p}, {notTerm (notTerm (Term.var p))}⟩)
    (hr17_eq : r_17 = ⟨{notTerm (Term.var p), Term.var q}, {orTerm (Term.var p) (Term.var q)}⟩)
    (hr18_eq : r_18 = ⟨{Term.var p, notTerm (Term.var q)}, {orTerm (Term.var p) (Term.var q)}⟩)
    (hZ : Z = orTerm (notTerm Y) Y ∨ Z = orTerm Y (notTerm Y)) :
    SetSetProvable (rBk p q) {X} {Z} := by
  classical
  let σ₁ : P → sigInfec.Term P := fun x ↦ if x = p then notTerm Y else Y
  have hσ₁p : σ₁ p = notTerm Y := by simp only [σ₁, ↓reduceIte]
  have hσ₁q : σ₁ q = Y := by simp only [σ₁, hpq.symm, ↓reduceIte]
  let σ₂ : P → sigInfec.Term P := fun x ↦ if x = p then Y else notTerm Y
  have hσ₂p : σ₂ p = Y := by simp only [σ₂, ↓reduceIte]
  have hσ₂q : σ₂ q = notTerm Y := by simp only [σ₂, hpq.symm, ↓reduceIte]
  rcases hZ with rfl | rfl
  · refine ⟨SetSetDerivIn.stepBase r_pair hrp
      (fun γ hγ ↦ by rw [hrp_eq] at hγ; exact Set.mem_singleton_iff.mp hγ)
      (fun _ _ ↦ Set.mem_univ _) fun δ hδ ↦ ?_⟩
    rw [hrp_eq] at hδ
    by_cases hδnY : δ = notTerm Y
    · subst δ
      refine SetSetDerivIn.step r_18 σ₁ hr18 (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _)
        fun δ' hδ' ↦ ?_
      · rw [hr18_eq] at hγ
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · simp only [subst_var_eq, hσ₁p]; exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff.mp hγ']
          simp only [subst_notTerm, subst_var_eq, hσ₁q]; exact Set.mem_insert _ _
      · rw [hr18_eq] at hδ'
        rw [Set.mem_singleton_iff.mp hδ']
        refine SetSetDerivIn.overlap ⟨_, ?_, Set.mem_singleton _⟩
        simp only [subst_orTerm, subst_var_eq, hσ₁p, hσ₁q]
        exact Set.mem_insert _ _
    · have hδY : δ = Y :=
        Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ).resolve_left hδnY)
      subst δ
      refine SetSetDerivIn.step r_2 (fun _ ↦ Y) hr2 (fun γ hγ ↦ ?_)
        (fun _ _ ↦ Set.mem_univ _) fun δ' hδ' ↦ ?_
      · rw [hr2_eq] at hγ
        rw [Set.mem_singleton_iff.mp hγ]
        simp only [subst_var_eq]; exact Set.mem_insert _ _
      · rw [hr2_eq] at hδ'
        rw [Set.mem_singleton_iff.mp hδ']
        refine SetSetDerivIn.step r_17 σ₁ hr17 (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _)
          fun δ₂ hδ₂ ↦ ?_
        · rw [hr17_eq] at hγ
          rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
          · simp only [subst_notTerm, subst_var_eq, hσ₁p]; exact Set.mem_insert _ _
          · rw [Set.mem_singleton_iff.mp hγ']
            simp only [subst_var_eq, hσ₁q]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rw [hr17_eq] at hδ₂
          rw [Set.mem_singleton_iff.mp hδ₂]
          refine SetSetDerivIn.overlap ⟨_, ?_, Set.mem_singleton _⟩
          simp only [subst_orTerm, subst_var_eq, hσ₁p, hσ₁q]
          exact Set.mem_insert _ _
  · refine ⟨SetSetDerivIn.stepBase r_pair hrp
      (fun γ hγ ↦ by rw [hrp_eq] at hγ; exact Set.mem_singleton_iff.mp hγ)
      (fun _ _ ↦ Set.mem_univ _) fun δ hδ ↦ ?_⟩
    rw [hrp_eq] at hδ
    by_cases hδnY : δ = notTerm Y
    · subst δ
      refine SetSetDerivIn.step r_17 σ₂ hr17 (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _)
        fun δ' hδ' ↦ ?_
      · rw [hr17_eq] at hγ
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · simp only [subst_notTerm, subst_var_eq, hσ₂p]; exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff.mp hγ']
          simp only [subst_var_eq, hσ₂q]; exact Set.mem_insert _ _
      · rw [hr17_eq] at hδ'
        rw [Set.mem_singleton_iff.mp hδ']
        refine SetSetDerivIn.overlap ⟨_, ?_, Set.mem_singleton _⟩
        simp only [subst_orTerm, subst_var_eq, hσ₂p, hσ₂q]
        exact Set.mem_insert _ _
    · have hδY : δ = Y :=
        Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ).resolve_left hδnY)
      subst δ
      refine SetSetDerivIn.step r_2 (fun _ ↦ Y) hr2 (fun γ hγ ↦ ?_)
        (fun _ _ ↦ Set.mem_univ _) fun δ' hδ' ↦ ?_
      · rw [hr2_eq] at hγ
        rw [Set.mem_singleton_iff.mp hγ]
        simp only [subst_var_eq]; exact Set.mem_insert _ _
      · rw [hr2_eq] at hδ'
        rw [Set.mem_singleton_iff.mp hδ']
        refine SetSetDerivIn.step r_18 σ₂ hr18 (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _)
          fun δ₂ hδ₂ ↦ ?_
        · rw [hr18_eq] at hγ
          rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
          · simp only [subst_var_eq, hσ₂p]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · rw [Set.mem_singleton_iff.mp hγ']
            simp only [subst_notTerm, subst_var_eq, hσ₂q]; exact Set.mem_insert _ _
        · rw [hr18_eq] at hδ₂
          rw [Set.mem_singleton_iff.mp hδ₂]
          refine SetSetDerivIn.overlap ⟨_, ?_, Set.mem_singleton _⟩
          simp only [subst_orTerm, subst_var_eq, hσ₂p, hσ₂q]
          exact Set.mem_insert _ _

private lemma rBkStar_split_pair_provable {p q : P} (hpq : p ≠ q)
    (r_star : SetSetRule sigInfec P) (hr_star : r_star ∈ (rBkStar p q).schemas)
    (X C₁ C₂ : sigInfec.Term P) (hr_eq : r_star = ⟨{X}, {orTerm C₁ C₂}⟩) :
    SetSetProvable (rBkStar p q) {X} {C₁, C₂} := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then C₁ else C₂
  have hσp : σ p = C₁ := by simp only [σ, ↓reduceIte]
  have hσq : σ q = C₂ := by simp only [σ, hpq.symm, ↓reduceIte]
  refine ⟨SetSetDerivIn.stepBase r_star hr_star
    (fun γ hγ ↦ by rw [hr_eq] at hγ; exact Set.mem_singleton_iff.mp hγ)
    (fun _ _ ↦ Set.mem_univ _) fun δ hδ ↦ ?_⟩
  rw [hr_eq] at hδ
  rw [Set.mem_singleton_iff.mp hδ]
  refine SetSetDerivIn.step (rBkRule20 p q) σ (by rw [rBkStar_schemas_def]; tauto)
    (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _) fun δ' hδ' ↦ ?_
  · rw [rBkRule20_eq] at hγ
    rw [Set.mem_singleton_iff.mp hγ]
    simp only [subst_orTerm, subst_var_eq, hσp, hσq]
    exact Set.mem_insert _ _
  · rw [rBkRule20_eq] at hδ'
    by_cases hδp : δ' = Term.var p
    · subst hδp
      exact SetSetDerivIn.overlap
        ⟨C₁, by simp only [subst_var_eq, hσp]; exact Set.mem_insert _ _, Set.mem_insert _ _⟩
    · have hδq : δ' = Term.var q :=
        Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ').resolve_left hδp)
      subst hδq
      exact SetSetDerivIn.overlap
        ⟨C₂, by simp only [subst_var_eq, hσq]; exact Set.mem_insert _ _,
          Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

/-- **Equivalence of $\mathsf{R}_{\mathbf{BK}\star}$ and $\mathsf{R}_{\mathbf{BK}}$** (`bk.tex`):
replacing $\mathbf{BK}^{\rhd}_{8,9,15,16}$ by $\mathbf{BK}_{8\star,9\star,15\star,16\star}$ induces
the exact same $\textsc{Set-Set}$ consequence relation whenever `p ≠ q`. -/
theorem rBkStar_setSetProvable_eq_rBk {p q : P} (hpq : p ≠ q) :
    SetSetProvable (rBkStar p q) = SetSetProvable (rBk p q) := by
  ext Γ Δ
  constructor
  · refine setSetProvable_mono_of_derivable (rBk_isFinitary p q) fun r hr ↦ ?_
    rw [rBkStar_schemas_def] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact rBk_pair_or_provable hpq (rBkRule8 p q) (rBkRule17 p q) (rBkRule18 p q) (rBkRule2 p)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        _ (Term.var p) _ rfl rfl rfl rfl (Or.inl rfl)
    · exact rBk_pair_or_provable hpq (rBkRule9 p q) (rBkRule17 p q) (rBkRule18 p q) (rBkRule2 p)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        _ (Term.var q) _ rfl rfl rfl rfl (Or.inl rfl)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact rBk_pair_or_provable hpq (rBkRule15 p q) (rBkRule17 p q) (rBkRule18 p q) (rBkRule2 p)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        _ (Term.var p) _ (by rw [rBkRule15_eq, Set.pair_comm]) rfl rfl rfl (Or.inr rfl)
    · exact rBk_pair_or_provable hpq (rBkRule16 p q) (rBkRule17 p q) (rBkRule18 p q) (rBkRule2 p)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        (by rw [rBk_schemas_def]; tauto) (by rw [rBk_schemas_def]; tauto)
        _ (Term.var q) _ (by rw [rBkRule16_eq, Set.pair_comm]) rfl rfl rfl (Or.inr rfl)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBk_schemas_def]; tauto)
  · refine setSetProvable_mono_of_derivable (rBkStar_isFinitary p q) fun r hr ↦ ?_
    rw [rBk_schemas_def] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact rBkStar_split_pair_provable hpq (rBkStarRule8 p q) (by rw [rBkStar_schemas_def]; tauto)
        _ _ _ rfl
    · exact rBkStar_split_pair_provable hpq (rBkStarRule9 p q) (by rw [rBkStar_schemas_def]; tauto)
        _ _ _ rfl
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact rBkStar_split_pair_provable hpq (rBkStarRule15 p q)
        (by rw [rBkStar_schemas_def]; tauto) _ _ _ rfl
    · exact rBkStar_split_pair_provable hpq (rBkStarRule16 p q)
        (by rw [rBkStar_schemas_def]; tauto) _ _ _ rfl
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)
    · exact SetSetProvable.rule_base (by rw [rBkStar_schemas_def]; tauto)

/-- Completeness equation `SetSetProvable (rBkStar p q) = bkMat.setSetRel P` when `p ≠ q`. -/
theorem rBkStar_setSetProvable_eq_bkMat {p q : P} (hpq : p ≠ q) :
    SetSetProvable (rBkStar p q) = bkMat.setSetRel P :=
  (rBkStar_setSetProvable_eq_rBk hpq).trans (rBk_setSetProvable_eq_bkMat hpq)

end BkStarSetSet

/-! ### De Morgan Derivation Example and Non-Analyticity (`ex:demorgan`) -/

section DeMorganAndNonAnalyticity

variable {P : Type*}

/-- **De Morgan Derivation Tree in $\mathsf{R}_{\mathbf{BK}\star}$** (`bk.tex`, `ex:demorgan`):
explicit unbounded `SetSetDerivIn` tree witnessing
$\neg(p \land q) \rhd_{\mathsf{R}_{\mathbf{BK}\star}} \neg p \lor \neg q$ whenever `p ≠ q`. -/
noncomputable def rBkStarDemorganDeriv {p q : P} (hpq : p ≠ q) :
    SetSetDerivIn (rBkStar p q) Set.univ
      {notTerm (andTerm (Term.var p) (Term.var q))}
      {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))} := by
  classical
  let vp : sigInfec.Term P := Term.var p
  let vq : sigInfec.Term P := Term.var q
  let np : sigInfec.Term P := notTerm vp
  let nq : sigInfec.Term P := notTerm vq
  let nnp : sigInfec.Term P := notTerm np
  let nnq : sigInfec.Term P := notTerm nq
  let pandq : sigInfec.Term P := andTerm vp vq
  let npandq : sigInfec.Term P := notTerm pandq
  let goal : sigInfec.Term P := orTerm np nq
  let σ20q : P → sigInfec.Term P := fun x ↦ if x = p then nq else vq
  have hσ20qp : σ20q p = nq := by simp only [σ20q, ↓reduceIte]
  have hσ20qq : σ20q q = vq := by simp only [σ20q, hpq.symm, ↓reduceIte]
  let σ20p : P → sigInfec.Term P := fun x ↦ if x = p then np else vp
  have hσ20pp : σ20p p = np := by simp only [σ20p, ↓reduceIte]
  have hσ20pq : σ20p q = vp := by simp only [σ20p, hpq.symm, ↓reduceIte]
  let σ18 : P → sigInfec.Term P := fun x ↦ if x = p then np else nq
  have hσ18p : σ18 p = np := by simp only [σ18, ↓reduceIte]
  have hσ18q : σ18 q = nq := by simp only [σ18, hpq.symm, ↓reduceIte]
  refine SetSetDerivIn.stepBase (rBkStarRule9 p q) (by rw [rBkStar_schemas_def]; tauto)
    (fun γ hγ ↦ by rw [rBkStarRule9_eq] at hγ; exact Set.mem_singleton_iff.mp hγ)
    (fun _ _ ↦ Set.mem_univ _) fun δ hδ ↦ ?_
  rw [rBkStarRule9_eq] at hδ
  rw [Set.mem_singleton_iff.mp hδ]
  refine SetSetDerivIn.step (rBkRule20 p q) σ20q (by rw [rBkStar_schemas_def]; tauto)
    (fun γ hγ ↦ by
      rw [rBkRule20_eq] at hγ
      rw [Set.mem_singleton_iff.mp hγ]
      simp only [subst_orTerm, subst_var_eq, hσ20qp, hσ20qq]
      exact Set.mem_insert _ _)
    (fun _ _ ↦ Set.mem_univ _) fun δ₁ hδ₁ ↦ ?_
  rw [rBkRule20_eq] at hδ₁
  by_cases hδ₁p : δ₁ = vp
  · subst hδ₁p
    simp only [vp, subst_var_eq, hσ20qp]
    refine SetSetDerivIn.stepBase (rBkStarRule8 p q) (by rw [rBkStar_schemas_def]; tauto)
      (fun γ hγ ↦ by
        rw [rBkStarRule8_eq] at hγ
        rw [Set.mem_singleton_iff.mp hγ]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (fun _ _ ↦ Set.mem_univ _) fun δ₂ hδ₂ ↦ ?_
    rw [rBkStarRule8_eq] at hδ₂
    rw [Set.mem_singleton_iff.mp hδ₂]
    refine SetSetDerivIn.step (rBkRule20 p q) σ20p (by rw [rBkStar_schemas_def]; tauto)
      (fun γ hγ ↦ by
        rw [rBkRule20_eq] at hγ
        rw [Set.mem_singleton_iff.mp hγ]
        simp only [subst_orTerm, subst_var_eq, hσ20pp, hσ20pq]
        exact Set.mem_insert _ _)
      (fun _ _ ↦ Set.mem_univ _) fun δ₃ hδ₃ ↦ ?_
    rw [rBkRule20_eq] at hδ₃
    by_cases hδ₃p : δ₃ = vp
    · subst hδ₃p
      simp only [vp, subst_var_eq, hσ20pp]
      refine SetSetDerivIn.step (rBkRule19 p q) σ18 (by rw [rBkStar_schemas_def]; tauto)
        (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _) fun δ₄ hδ₄ ↦ ?_
      · rw [rBkRule19_eq] at hγ
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · simp only [subst_var_eq, hσ18p]; exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff.mp hγ']
          simp only [subst_var_eq, hσ18q]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [rBkRule19_eq] at hδ₄
        rw [Set.mem_singleton_iff.mp hδ₄]
        refine SetSetDerivIn.overlap ⟨goal, ?_, Set.mem_singleton _⟩
        simp only [subst_orTerm, subst_var_eq, hσ18p, hσ18q]
        exact Set.mem_insert _ _
    · have hδ₃q : δ₃ = vq :=
        Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ₃).resolve_left hδ₃p)
      subst hδ₃q
      simp only [vq, subst_var_eq, hσ20pq]
      refine SetSetDerivIn.stepBase (rBkRule2 p) (by rw [rBkStar_schemas_def]; tauto)
        (fun γ hγ ↦ by
          rw [rBkRule2_eq] at hγ
          rw [Set.mem_singleton_iff.mp hγ]
          exact Set.mem_insert _ _)
        (fun _ _ ↦ Set.mem_univ _) fun δ₄ hδ₄ ↦ ?_
      rw [rBkRule2_eq] at hδ₄
      rw [Set.mem_singleton_iff.mp hδ₄]
      refine SetSetDerivIn.step (rBkRule17 p q) σ18 (by rw [rBkStar_schemas_def]; tauto)
        (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _) fun δ₅ hδ₅ ↦ ?_
      · rw [rBkRule17_eq] at hγ
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · simp only [subst_notTerm, subst_var_eq, hσ18p]
          exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff.mp hγ']
          simp only [subst_var_eq, hσ18q]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert _ _)))
      · rw [rBkRule17_eq] at hδ₅
        rw [Set.mem_singleton_iff.mp hδ₅]
        refine SetSetDerivIn.overlap ⟨goal, ?_, Set.mem_singleton _⟩
        simp only [subst_orTerm, subst_var_eq, hσ18p, hσ18q]
        exact Set.mem_insert _ _
  · have hδ₁q : δ₁ = vq :=
      Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ₁).resolve_left hδ₁p)
    subst hδ₁q
    simp only [vq, subst_var_eq, hσ20qq]
    refine SetSetDerivIn.step (rBkRule2 p) (fun _ ↦ vq) (by rw [rBkStar_schemas_def]; tauto)
      (fun γ hγ ↦ by
        rw [rBkRule2_eq] at hγ
        rw [Set.mem_singleton_iff.mp hγ]
        simp only [subst_var_eq]
        exact Set.mem_insert _ _)
      (fun _ _ ↦ Set.mem_univ _) fun δ₂ hδ₂ ↦ ?_
    rw [rBkRule2_eq] at hδ₂
    rw [Set.mem_singleton_iff.mp hδ₂]
    refine SetSetDerivIn.stepBase (rBkStarRule8 p q) (by rw [rBkStar_schemas_def]; tauto)
      (fun γ hγ ↦ by
        rw [rBkStarRule8_eq] at hγ
        rw [Set.mem_singleton_iff.mp hγ]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))
      (fun _ _ ↦ Set.mem_univ _) fun δ₃ hδ₃ ↦ ?_
    rw [rBkStarRule8_eq] at hδ₃
    rw [Set.mem_singleton_iff.mp hδ₃]
    refine SetSetDerivIn.step (rBkRule20 p q) σ20p (by rw [rBkStar_schemas_def]; tauto)
      (fun γ hγ ↦ by
        rw [rBkRule20_eq] at hγ
        rw [Set.mem_singleton_iff.mp hγ]
        simp only [subst_orTerm, subst_var_eq, hσ20pp, hσ20pq]
        exact Set.mem_insert _ _)
      (fun _ _ ↦ Set.mem_univ _) fun δ₄ hδ₄ ↦ ?_
    rw [rBkRule20_eq] at hδ₄
    by_cases hδ₄p : δ₄ = vp
    · subst hδ₄p
      simp only [vp, subst_var_eq, hσ20pp]
      refine SetSetDerivIn.step (rBkRule18 p q) σ18 (by rw [rBkStar_schemas_def]; tauto)
        (fun γ hγ ↦ ?_) (fun _ _ ↦ Set.mem_univ _) fun δ₅ hδ₅ ↦ ?_
      · rw [rBkRule18_eq] at hγ
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · simp only [subst_var_eq, hσ18p]; exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff.mp hγ']
          simp only [subst_notTerm, subst_var_eq, hσ18q]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [rBkRule18_eq] at hδ₅
        rw [Set.mem_singleton_iff.mp hδ₅]
        refine SetSetDerivIn.overlap ⟨goal, ?_, Set.mem_singleton _⟩
        simp only [subst_orTerm, subst_var_eq, hσ18p, hσ18q]
        exact Set.mem_insert _ _
    · have hδ₄q : δ₄ = vq :=
        Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hδ₄).resolve_left hδ₄p)
      subst hδ₄q
      simp only [vq, subst_var_eq, hσ20pq]
      refine SetSetDerivIn.stepBase (rBkRule4 p q) (by rw [rBkStar_schemas_def]; tauto)
        (fun γ hγ ↦ by
          rw [rBkRule4_eq] at hγ
          rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
          · exact Set.mem_insert _ _
          · rw [Set.mem_singleton_iff.mp hγ']
            exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (Set.mem_insert _ _))))
        (fun _ _ ↦ Set.mem_univ _) fun δ₅ hδ₅ ↦ ?_
      rw [rBkRule4_eq] at hδ₅
      rw [Set.mem_singleton_iff.mp hδ₅]
      refine SetSetDerivIn.discont (rBkRule1 p) (fun _ ↦ pandq)
        (by rw [rBkStar_schemas_def]; tauto)
        (fun γ hγ ↦ by
          rw [rBkRule1_eq] at hγ
          rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
          · simp only [subst_var_eq]; exact Set.mem_insert _ _
          · rw [Set.mem_singleton_iff.mp hγ']
            simp only [subst_notTerm, subst_var_eq]
            exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                (Set.mem_singleton _))))))) rfl

/-- Provability of $\neg(p \land q) \rhd_{\mathsf{R}_{\mathbf{BK}\star}} \neg p \lor \neg q$
when `p ≠ q` (`bk.tex`, `ex:demorgan`). -/
theorem rBkStar_demorgan_provable {p q : P} (hpq : p ≠ q) :
    SetSetProvable (rBkStar p q)
      {notTerm (andTerm (Term.var p) (Term.var q))}
      {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))} :=
  ⟨rBkStarDemorganDeriv hpq⟩

private lemma mem_demorgan_S0_cases {p q : P} {t : sigInfec.Term P}
    (ht : t ∈ Term.setSubtermClosure
      ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
        {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))})) :
    t = notTerm (andTerm (Term.var p) (Term.var q)) ∨
      t = andTerm (Term.var p) (Term.var q) ∨
      t = orTerm (notTerm (Term.var p)) (notTerm (Term.var q)) ∨
      t = notTerm (Term.var p) ∨ t = notTerm (Term.var q) ∨
      t = Term.var p ∨ t = Term.var q := by
  simp only [Term.mem_setSubtermClosure_iff, Set.mem_union, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, isSubterm_notTerm_iff, isSubterm_andTerm_iff,
    isSubterm_orTerm_iff, Term.isSubterm_var_iff] at ht
  tauto

private lemma mem_demorgan_S_cases {p q : P} {u : sigInfec.Term P}
    (hu : u ∈ Term.sepSubtermClosure thetaPwkBk
      ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
        {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))})) :
    (u ∈ Term.setSubtermClosure
      ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
        {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))})) ∨
      ∃ t ∈ Term.setSubtermClosure
        ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
          {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))}),
        u = notTerm t := by
  rw [sepSubtermClosure_thetaPwkBk_eq] at hu
  rcases Term.mem_sepSubtermClosure_iff.mp hu with h0 | ⟨θ, hθ, t, ht, rfl⟩
  · exact Or.inl h0
  · rw [Set.mem_singleton_iff.mp hθ]
    exact Or.inr ⟨t, ht, by simp only [Term.applyUnary_def, subst_notTerm, subst_var_eq]⟩

private lemma orTerm_not_mem_demorgan_S {p q : P} (a b : sigInfec.Term P)
    (hu : orTerm a b ∈ Term.sepSubtermClosure thetaPwkBk
      ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
        {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))})) :
    a = notTerm (Term.var p) ∧ b = notTerm (Term.var q) := by
  rcases mem_demorgan_S_cases hu with h0 | ⟨t, _, heq⟩
  · rcases mem_demorgan_S0_cases h0 with h | h | h | h | h | h | h
    · exact False.elim (orTerm_ne_notTerm _ _ _ h)
    · exact False.elim (orTerm_ne_andTerm _ _ _ _ h)
    · exact orTerm_inj.mp h
    · exact False.elim (orTerm_ne_notTerm _ _ _ h)
    · exact False.elim (orTerm_ne_notTerm _ _ _ h)
    · exact False.elim (orTerm_ne_var _ _ _ h)
    · exact False.elim (orTerm_ne_var _ _ _ h)
  · exact False.elim (orTerm_ne_notTerm _ _ _ heq)

private lemma andTerm_not_mem_demorgan_S {p q : P} (a b : sigInfec.Term P)
    (hu : andTerm a b ∈ Term.sepSubtermClosure thetaPwkBk
      ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
        {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))})) :
    a = Term.var p ∧ b = Term.var q := by
  rcases mem_demorgan_S_cases hu with h0 | ⟨t, _, heq⟩
  · rcases mem_demorgan_S0_cases h0 with h | h | h | h | h | h | h
    · exact False.elim (andTerm_ne_notTerm _ _ _ h)
    · exact andTerm_inj.mp h
    · exact False.elim (andTerm_ne_orTerm _ _ _ _ h)
    · exact False.elim (andTerm_ne_notTerm _ _ _ h)
    · exact False.elim (andTerm_ne_notTerm _ _ _ h)
    · exact False.elim (andTerm_ne_var _ _ _ h)
    · exact False.elim (andTerm_ne_var _ _ _ h)
  · exact False.elim (andTerm_ne_notTerm _ _ _ heq)

private lemma notTerm_mem_demorgan_S {p q : P} (c : sigInfec.Term P)
    (hu : notTerm c ∈ Term.sepSubtermClosure thetaPwkBk
      ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
        {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))})) :
    c = notTerm (andTerm (Term.var p) (Term.var q)) ∨
      c = andTerm (Term.var p) (Term.var q) ∨
      c = orTerm (notTerm (Term.var p)) (notTerm (Term.var q)) ∨
      c = notTerm (Term.var p) ∨ c = notTerm (Term.var q) ∨
      c = Term.var p ∨ c = Term.var q := by
  rcases mem_demorgan_S_cases hu with h0 | ⟨t, ht, heq⟩
  · rcases mem_demorgan_S0_cases h0 with h | h | h | h | h | h | h
    · exact Or.inr (Or.inl (notTerm_inj.mp h))
    · exact False.elim (notTerm_ne_andTerm _ _ _ h)
    · exact False.elim (notTerm_ne_orTerm _ _ _ h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (notTerm_inj.mp h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (notTerm_inj.mp h))))))
    · exact False.elim (notTerm_ne_var _ _ h)
    · exact False.elim (notTerm_ne_var _ _ h)
  · rw [notTerm_inj.mp heq]
    exact mem_demorgan_S0_cases ht

private lemma no_rBkStar_demorgan_derivIn {p q : P}
    (d : SetSetDerivIn (rBkStar p q)
      (Term.sepSubtermClosure thetaPwkBk
        ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
          {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))}))
      {notTerm (andTerm (Term.var p) (Term.var q))}
      {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))}) :
    False := by
  let S := Term.sepSubtermClosure thetaPwkBk
    ({notTerm (andTerm (Term.var p) (Term.var q))} ∪
      {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))})
  let npq := notTerm (andTerm (Term.var p) (Term.var q))
  let g := orTerm (notTerm (Term.var p)) (notTerm (Term.var q))
  have haux : ∀ {Γ' Δ' : Set (sigInfec.Term P)},
      SetSetDerivIn (rBkStar p q) S Γ' Δ' → Γ' ⊆ {npq} → Δ' = {g} → False := by
    intro Γ' Δ' d' hΓ' hΔ'
    cases d' with
    | overlap h =>
      rcases h with ⟨φ, hφΓ, hφg⟩
      rw [hΔ'] at hφg
      rw [Set.mem_singleton_iff.mp (hΓ' hφΓ)] at hφg
      exact absurd (Set.mem_singleton_iff.mp hφg) (notTerm_ne_orTerm _ _ _)
    | @step _ _ r σ hr hpre hS _ =>
      have hprem : ∀ γ ∈ r.premises, γ.subst σ = npq := fun γ hγ ↦
        Set.mem_singleton_iff.mp (hΓ' (hpre γ hγ))
      rw [rBkStar_schemas_def] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h1 := hprem (Term.var p) (by rw [rBkRule1_eq]; exact Set.mem_insert _ _)
        have h2 := hprem (notTerm (Term.var p))
          (by rw [rBkRule1_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [subst_var_eq] at h1
        rw [subst_notTerm, subst_var_eq, h1] at h2
        exact absurd (notTerm_inj.mp h2) (notTerm_ne_andTerm _ _ _)
      · have h1 := hprem (Term.var p) (by rw [rBkRule2_eq]; exact Set.mem_singleton _)
        rw [subst_var_eq] at h1
        have hconc := hS (notTerm (notTerm (Term.var p)))
          (by rw [rBkRule2_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_notTerm, subst_var_eq, h1] at hconc
        rcases notTerm_mem_demorgan_S _ hconc with h | h | h | h | h | h | h
        · exact absurd (notTerm_inj.mp h) (notTerm_ne_andTerm _ _ _)
        · exact absurd h (notTerm_ne_andTerm _ _ _)
        · exact absurd h (notTerm_ne_orTerm _ _ _)
        · exact absurd (notTerm_inj.mp h) (notTerm_ne_var _ _)
        · exact absurd (notTerm_inj.mp h) (notTerm_ne_var _ _)
        · exact absurd h (notTerm_ne_var _ _)
        · exact absurd h (notTerm_ne_var _ _)
      · have h1 := hprem (notTerm (notTerm (Term.var p)))
          (by rw [rBkRule3_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_notTerm, subst_var_eq] at h1
        exact absurd (notTerm_inj.mp h1) (notTerm_ne_andTerm _ _ _)
      · have hconc := hS (andTerm (Term.var p) (Term.var q))
          (by rw [rBkRule4_eq]; exact Set.mem_singleton _)
        rw [subst_andTerm, subst_var_eq] at hconc
        have h1 := hprem (Term.var p) (by rw [rBkRule4_eq]; exact Set.mem_insert _ _)
        rw [subst_var_eq] at h1
        exact absurd (h1 ▸ (andTerm_not_mem_demorgan_S _ _ hconc).1) (notTerm_ne_var _ _)
      · have hconc := hS (notTerm (andTerm (Term.var p) (Term.var q)))
          (by rw [rBkRule5_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_andTerm, subst_var_eq] at hconc
        have h1 := hprem (notTerm (Term.var p)) (by rw [rBkRule5_eq]; exact Set.mem_insert _ _)
        rw [subst_notTerm, subst_var_eq] at h1
        have hσp : σ p = andTerm (Term.var p) (Term.var q) := notTerm_inj.mp h1
        rcases notTerm_mem_demorgan_S _ hconc with h | h | h | h | h | h | h
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd (hσp ▸ (andTerm_inj.mp h).1) (andTerm_ne_var _ _ _)
        · exact absurd h (andTerm_ne_orTerm _ _ _ _)
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd h (andTerm_ne_var _ _ _)
        · exact absurd h (andTerm_ne_var _ _ _)
      · have hconc := hS (notTerm (andTerm (Term.var p) (Term.var q)))
          (by rw [rBkRule6_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_andTerm, subst_var_eq] at hconc
        have h1 := hprem (notTerm (Term.var p)) (by rw [rBkRule6_eq]; exact Set.mem_insert _ _)
        rw [subst_notTerm, subst_var_eq] at h1
        have hσp : σ p = andTerm (Term.var p) (Term.var q) := notTerm_inj.mp h1
        rcases notTerm_mem_demorgan_S _ hconc with h | h | h | h | h | h | h
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd (hσp ▸ (andTerm_inj.mp h).1) (andTerm_ne_var _ _ _)
        · exact absurd h (andTerm_ne_orTerm _ _ _ _)
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd h (andTerm_ne_var _ _ _)
        · exact absurd h (andTerm_ne_var _ _ _)
      · have hconc := hS (notTerm (andTerm (Term.var p) (Term.var q)))
          (by rw [rBkRule7_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_andTerm, subst_var_eq] at hconc
        have h1 := hprem (Term.var p) (by rw [rBkRule7_eq]; exact Set.mem_insert _ _)
        rw [subst_var_eq] at h1
        rcases notTerm_mem_demorgan_S _ hconc with h | h | h | h | h | h | h
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd (h1 ▸ (andTerm_inj.mp h).1) (notTerm_ne_var _ _)
        · exact absurd h (andTerm_ne_orTerm _ _ _ _)
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd h (andTerm_ne_notTerm _ _ _)
        · exact absurd h (andTerm_ne_var _ _ _)
        · exact absurd h (andTerm_ne_var _ _ _)
      · have h1 := hprem (notTerm (andTerm (Term.var p) (Term.var q)))
          (by rw [rBkStarRule8_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_andTerm, subst_var_eq] at h1
        have hσp : σ p = Term.var p := (andTerm_inj.mp (notTerm_inj.mp h1)).1
        have hconc := hS (orTerm (notTerm (Term.var p)) (Term.var p))
          (by rw [rBkStarRule8_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm, subst_notTerm, subst_var_eq, hσp] at hconc
        exact absurd (orTerm_not_mem_demorgan_S _ _ hconc).2 (var_ne_notTerm _ _)
      · have h1 := hprem (notTerm (andTerm (Term.var p) (Term.var q)))
          (by rw [rBkStarRule9_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_andTerm, subst_var_eq] at h1
        have hσq : σ q = Term.var q := (andTerm_inj.mp (notTerm_inj.mp h1)).2
        have hconc := hS (orTerm (notTerm (Term.var q)) (Term.var q))
          (by rw [rBkStarRule9_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm, subst_notTerm, subst_var_eq, hσq] at hconc
        exact absurd (orTerm_not_mem_demorgan_S _ _ hconc).2 (var_ne_notTerm _ _)
      · have h1 := hprem (andTerm (Term.var p) (Term.var q))
          (by rw [rBkRule10_eq]; exact Set.mem_singleton _)
        rw [subst_andTerm] at h1
        exact absurd h1 (andTerm_ne_notTerm _ _ _)
      · have h1 := hprem (andTerm (Term.var p) (Term.var q))
          (by rw [rBkRule11_eq]; exact Set.mem_singleton _)
        rw [subst_andTerm] at h1
        exact absurd h1 (andTerm_ne_notTerm _ _ _)
      · have hconc := hS (notTerm (orTerm (Term.var p) (Term.var q)))
          (by rw [rBkRule12_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_orTerm, subst_var_eq] at hconc
        rcases notTerm_mem_demorgan_S _ hconc with h | h | h | h | h | h | h
        · exact absurd h (orTerm_ne_notTerm _ _ _)
        · exact absurd h (orTerm_ne_andTerm _ _ _ _)
        · have h1 := hprem (notTerm (Term.var p)) (by rw [rBkRule12_eq]; exact Set.mem_insert _ _)
          rw [subst_notTerm, subst_var_eq] at h1
          have hσp : σ p = andTerm (Term.var p) (Term.var q) := notTerm_inj.mp h1
          exact absurd (hσp ▸ (orTerm_inj.mp h).1) (andTerm_ne_notTerm _ _ _)
        · exact absurd h (orTerm_ne_notTerm _ _ _)
        · exact absurd h (orTerm_ne_notTerm _ _ _)
        · exact absurd h (orTerm_ne_var _ _ _)
        · exact absurd h (orTerm_ne_var _ _ _)
      · have h1 := hprem (notTerm (orTerm (Term.var p) (Term.var q)))
          (by rw [rBkRule13_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_orTerm] at h1
        exact absurd (notTerm_inj.mp h1) (orTerm_ne_andTerm _ _ _ _)
      · have h1 := hprem (notTerm (orTerm (Term.var p) (Term.var q)))
          (by rw [rBkRule14_eq]; exact Set.mem_singleton _)
        rw [subst_notTerm, subst_orTerm] at h1
        exact absurd (notTerm_inj.mp h1) (orTerm_ne_andTerm _ _ _ _)
      · have h1 := hprem (orTerm (Term.var p) (Term.var q))
          (by rw [rBkStarRule15_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm] at h1
        exact absurd h1 (orTerm_ne_notTerm _ _ _)
      · have h1 := hprem (orTerm (Term.var p) (Term.var q))
          (by rw [rBkStarRule16_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm] at h1
        exact absurd h1 (orTerm_ne_notTerm _ _ _)
      · have h1 := hprem (notTerm (Term.var p)) (by rw [rBkRule17_eq]; exact Set.mem_insert _ _)
        rw [subst_notTerm, subst_var_eq] at h1
        have hconc := hS (orTerm (Term.var p) (Term.var q))
          (by rw [rBkRule17_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm, subst_var_eq] at hconc
        exact absurd ((notTerm_inj.mp h1) ▸ (orTerm_not_mem_demorgan_S _ _ hconc).1)
          (andTerm_ne_notTerm _ _ _)
      · have h1 := hprem (Term.var p) (by rw [rBkRule18_eq]; exact Set.mem_insert _ _)
        rw [subst_var_eq] at h1
        have hconc := hS (orTerm (Term.var p) (Term.var q))
          (by rw [rBkRule18_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm, subst_var_eq] at hconc
        exact absurd (notTerm_inj.mp (h1 ▸ (orTerm_not_mem_demorgan_S _ _ hconc).1))
          (andTerm_ne_var _ _ _)
      · have h1 := hprem (Term.var p) (by rw [rBkRule19_eq]; exact Set.mem_insert _ _)
        rw [subst_var_eq] at h1
        have hconc := hS (orTerm (Term.var p) (Term.var q))
          (by rw [rBkRule19_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm, subst_var_eq] at hconc
        exact absurd (notTerm_inj.mp (h1 ▸ (orTerm_not_mem_demorgan_S _ _ hconc).1))
          (andTerm_ne_var _ _ _)
      · have h1 := hprem (orTerm (Term.var p) (Term.var q))
          (by rw [rBkRule20_eq]; exact Set.mem_singleton _)
        rw [subst_orTerm] at h1
        exact absurd h1 (orTerm_ne_notTerm _ _ _)
  exact haux d Set.Subset.rfl rfl

/-- **Failure of $\{p, \neg p\}$-analyticity for $\mathsf{R}_{\mathbf{BK}\star}$**
(`bk.tex`, Remark following `ex:demorgan`): `rBkStar p q` is not `thetaPwkBk`-analytic whenever
`p ≠ q`, witnessed by the De Morgan consecution
$\neg(p \land q) \rhd \neg p \lor \neg q$. -/
theorem not_rBkStar_isThetaAnalytic {p q : P} (hpq : p ≠ q) :
    ¬ (rBkStar p q).IsThetaAnalytic thetaPwkBk := by
  intro han
  obtain ⟨d⟩ := han
    {notTerm (andTerm (Term.var p) (Term.var q))}
    {orTerm (notTerm (Term.var p)) (notTerm (Term.var q))}
    (rBkStar_demorgan_provable hpq)
  exact no_rBkStar_demorgan_derivIn d

end DeMorganAndNonAnalyticity

end WeakKleene
