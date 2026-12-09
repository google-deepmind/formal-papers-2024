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

/-!
# Analytic $\textsc{Set-Set}$ Calculus $\mathsf{R}_{\mathbf{PWK}}$ for Paraconsistent Weak Kleene

Formalization of the first half of Section 4 (`pwk.tex`) of Vitor Greati, Sérgio Marcelino, and
Umberto Rivieccio, *Finite Hilbert systems for Weak Kleene logics* (`arXiv:2401.03265`): the
twenty-schema $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbf{PWK}}$, soundness for
$\mathbb{M}_{\mathbf{PWK}}$, $\{p, \neg p\}$-analyticity (`rPwk_isThetaAnalytic`), and
completeness (`rPwk_setSetProvable_eq_pwkMat`).

## Main declarations

- `WeakKleene.rPwkRule1`, ..., `WeakKleene.rPwkRule20`, `WeakKleene.rPwk`.
- `WeakKleene.rPwk_isFinitary`, `WeakKleene.rPwk_finite_schemas`,
  `WeakKleene.rPwk_soundForMatrix`.
- `WeakKleene.rPwk_provableIn_theta_of_pwkMat`, `WeakKleene.rPwk_isThetaAnalytic_and_complete`,
  `WeakKleene.rPwk_isThetaAnalytic`, `WeakKleene.rPwk_setSetProvable_eq_pwkMat`.

## Source correspondence

- `pwk.tex` (`arXiv:2401.03265`):
  - Definition of $\mathsf{R}_{\mathbf{PWK}}$ (`\mathbf{PWK}^{\rhd}_1`–`\mathbf{PWK}^{\rhd}_{20}`).
  - Theorem establishing $\{p, \neg p\}$-analyticity and
    $\rhd_{\mathsf{R}_{\mathbf{PWK}}} = \rhd_{\mathbf{PWK}}$.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

/-! ### Set-Set Axiomatization $\mathsf{R}_{\mathbf{PWK}}$ (`pwk.tex`) -/

section PwkSetSet

variable {P : Type*}

/-- Rule $\mathbf{PWK}^{\rhd}_1$: $\varnothing / \{p, \neg p\}$. -/
def rPwkRule1 (p : P) : SetSetRule sigInfec P where
  premises := ∅
  conclusions := {Term.var p, notTerm (Term.var p)}

/-- Rule $\mathbf{PWK}^{\rhd}_2$: $\{p\} / \{\neg\neg p\}$. -/
def rPwkRule2 (p : P) : SetSetRule sigInfec P where
  premises := {Term.var p}
  conclusions := {notTerm (notTerm (Term.var p))}

/-- Rule $\mathbf{PWK}^{\rhd}_3$: $\{\neg\neg p\} / \{p\}$. -/
def rPwkRule3 (p : P) : SetSetRule sigInfec P where
  premises := {notTerm (notTerm (Term.var p))}
  conclusions := {Term.var p}

/-- Rule $\mathbf{PWK}^{\rhd}_4$: $\{p, q\} / \{p \land q\}$. -/
def rPwkRule4 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, Term.var q}
  conclusions := {andTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_5$: $\{p \land q\} / \{p, q\}$. -/
def rPwkRule5 (p q : P) : SetSetRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p, Term.var q}

/-- Rule $\mathbf{PWK}^{\rhd}_6$: $\{p \land q\} / \{p, \neg q\}$. -/
def rPwkRule6 (p q : P) : SetSetRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p, notTerm (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_7$: $\{p \land q\} / \{\neg p, q\}$. -/
def rPwkRule7 (p q : P) : SetSetRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusions := {notTerm (Term.var p), Term.var q}

/-- Rule $\mathbf{PWK}^{\rhd}_8$: $\{\neg(p \land q)\} / \{\neg p, \neg q\}$. -/
def rPwkRule8 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (andTerm (Term.var p) (Term.var q))}
  conclusions := {notTerm (Term.var p), notTerm (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_9$: $\{p, \neg p\} / \{p \land q\}$. -/
def rPwkRule9 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var p)}
  conclusions := {andTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_{10}$: $\{\neg p\} / \{\neg(p \land q)\}$. -/
def rPwkRule10 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (Term.var p)}
  conclusions := {notTerm (andTerm (Term.var p) (Term.var q))}

/-- Rule $\mathbf{PWK}^{\rhd}_{11}$: $\{q, \neg q\} / \{p \land q\}$. -/
def rPwkRule11 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var q, notTerm (Term.var q)}
  conclusions := {andTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_{12}$: $\{\neg q\} / \{\neg(p \land q)\}$. -/
def rPwkRule12 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (Term.var q)}
  conclusions := {notTerm (andTerm (Term.var p) (Term.var q))}

/-- Rule $\mathbf{PWK}^{\rhd}_{13}$: $\{p\} / \{p \lor q\}$. -/
def rPwkRule13 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p}
  conclusions := {orTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_{14}$: $\{q\} / \{p \lor q\}$. -/
def rPwkRule14 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var q}
  conclusions := {orTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_{15}$: $\{p \lor q\} / \{p, q\}$. -/
def rPwkRule15 (p q : P) : SetSetRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p, Term.var q}

/-- Rule $\mathbf{PWK}^{\rhd}_{16}$: $\{\neg(p \lor q)\} / \{p, \neg q\}$. -/
def rPwkRule16 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (orTerm (Term.var p) (Term.var q))}
  conclusions := {Term.var p, notTerm (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_{17}$: $\{\neg(p \lor q)\} / \{\neg p, q\}$. -/
def rPwkRule17 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (orTerm (Term.var p) (Term.var q))}
  conclusions := {notTerm (Term.var p), Term.var q}

/-- Rule $\mathbf{PWK}^{\rhd}_{18}$: $\{\neg(p \lor q)\} / \{\neg p, \neg q\}$. -/
def rPwkRule18 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (orTerm (Term.var p) (Term.var q))}
  conclusions := {notTerm (Term.var p), notTerm (Term.var q)}

/-- Rule $\mathbf{PWK}^{\rhd}_{19}$: $\{p, \neg p\} / \{\neg(p \lor q)\}$. -/
def rPwkRule19 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var p)}
  conclusions := {notTerm (orTerm (Term.var p) (Term.var q))}

/-- Rule $\mathbf{PWK}^{\rhd}_{20}$: $\{q, \neg q\} / \{\neg(p \lor q)\}$. -/
def rPwkRule20 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var q, notTerm (Term.var q)}
  conclusions := {notTerm (orTerm (Term.var p) (Term.var q))}

@[simp]
theorem rPwkRule1_eq (p : P) :
    rPwkRule1 p = ⟨∅, {Term.var p, notTerm (Term.var p)}⟩ := rfl

@[simp]
theorem rPwkRule2_eq (p : P) :
    rPwkRule2 p = ⟨{Term.var p}, {notTerm (notTerm (Term.var p))}⟩ := rfl

@[simp]
theorem rPwkRule3_eq (p : P) :
    rPwkRule3 p = ⟨{notTerm (notTerm (Term.var p))}, {Term.var p}⟩ := rfl

@[simp]
theorem rPwkRule4_eq (p q : P) :
    rPwkRule4 p q = ⟨{Term.var p, Term.var q}, {andTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule5_eq (p q : P) :
    rPwkRule5 p q = ⟨{andTerm (Term.var p) (Term.var q)}, {Term.var p, Term.var q}⟩ := rfl

@[simp]
theorem rPwkRule6_eq (p q : P) :
    rPwkRule6 p q =
      ⟨{andTerm (Term.var p) (Term.var q)}, {Term.var p, notTerm (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule7_eq (p q : P) :
    rPwkRule7 p q =
      ⟨{andTerm (Term.var p) (Term.var q)}, {notTerm (Term.var p), Term.var q}⟩ := rfl

@[simp]
theorem rPwkRule8_eq (p q : P) :
    rPwkRule8 p q =
      ⟨{notTerm (andTerm (Term.var p) (Term.var q))},
        {notTerm (Term.var p), notTerm (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule9_eq (p q : P) :
    rPwkRule9 p q =
      ⟨{Term.var p, notTerm (Term.var p)}, {andTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule10_eq (p q : P) :
    rPwkRule10 p q =
      ⟨{notTerm (Term.var p)}, {notTerm (andTerm (Term.var p) (Term.var q))}⟩ := rfl

@[simp]
theorem rPwkRule11_eq (p q : P) :
    rPwkRule11 p q =
      ⟨{Term.var q, notTerm (Term.var q)}, {andTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule12_eq (p q : P) :
    rPwkRule12 p q =
      ⟨{notTerm (Term.var q)}, {notTerm (andTerm (Term.var p) (Term.var q))}⟩ := rfl

@[simp]
theorem rPwkRule13_eq (p q : P) :
    rPwkRule13 p q = ⟨{Term.var p}, {orTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule14_eq (p q : P) :
    rPwkRule14 p q = ⟨{Term.var q}, {orTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule15_eq (p q : P) :
    rPwkRule15 p q = ⟨{orTerm (Term.var p) (Term.var q)}, {Term.var p, Term.var q}⟩ := rfl

@[simp]
theorem rPwkRule16_eq (p q : P) :
    rPwkRule16 p q =
      ⟨{notTerm (orTerm (Term.var p) (Term.var q))}, {Term.var p, notTerm (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule17_eq (p q : P) :
    rPwkRule17 p q =
      ⟨{notTerm (orTerm (Term.var p) (Term.var q))}, {notTerm (Term.var p), Term.var q}⟩ := rfl

@[simp]
theorem rPwkRule18_eq (p q : P) :
    rPwkRule18 p q =
      ⟨{notTerm (orTerm (Term.var p) (Term.var q))},
        {notTerm (Term.var p), notTerm (Term.var q)}⟩ := rfl

@[simp]
theorem rPwkRule19_eq (p q : P) :
    rPwkRule19 p q =
      ⟨{Term.var p, notTerm (Term.var p)}, {notTerm (orTerm (Term.var p) (Term.var q))}⟩ := rfl

@[simp]
theorem rPwkRule20_eq (p q : P) :
    rPwkRule20 p q =
      ⟨{Term.var q, notTerm (Term.var q)}, {notTerm (orTerm (Term.var p) (Term.var q))}⟩ := rfl

/-- The twenty-schema $\textsc{Set-Set}$ Hilbert calculus $\mathsf{R}_{\mathbf{PWK}}$
(`pwk.tex`, Definition of $\mathsf{R}_{\mathbf{PWK}}$). -/
def rPwk (p q : P) : SetSetCalculus sigInfec P where
  schemas :=
    {rPwkRule1 p, rPwkRule2 p, rPwkRule3 p, rPwkRule4 p q, rPwkRule5 p q,
      rPwkRule6 p q, rPwkRule7 p q, rPwkRule8 p q, rPwkRule9 p q, rPwkRule10 p q,
      rPwkRule11 p q, rPwkRule12 p q, rPwkRule13 p q, rPwkRule14 p q, rPwkRule15 p q,
      rPwkRule16 p q, rPwkRule17 p q, rPwkRule18 p q, rPwkRule19 p q, rPwkRule20 p q}

/-- Definitional characterization of the rule schemas of `rPwk p q`. -/
theorem rPwk_schemas_def (p q : P) :
    (rPwk p q).schemas =
      {rPwkRule1 p, rPwkRule2 p, rPwkRule3 p, rPwkRule4 p q, rPwkRule5 p q,
        rPwkRule6 p q, rPwkRule7 p q, rPwkRule8 p q, rPwkRule9 p q, rPwkRule10 p q,
        rPwkRule11 p q, rPwkRule12 p q, rPwkRule13 p q, rPwkRule14 p q, rPwkRule15 p q,
        rPwkRule16 p q, rPwkRule17 p q, rPwkRule18 p q, rPwkRule19 p q, rPwkRule20 p q} := rfl

/-- `rPwk p q` is finitary. -/
theorem rPwk_isFinitary (p q : P) : (rPwk p q).IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨Set.finite_empty, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩

/-- `rPwk p q` has finitely many rule schemas. -/
theorem rPwk_finite_schemas (p q : P) : (rPwk p q).schemas.Finite := by
  rw [rPwk_schemas_def]
  exact (((((((((((((((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _

/-- Designation of Weak Kleene disjunction in `pwkMat`. -/
theorem pwk_orTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.or a b ∈ pwkMat.designated ↔
      a ∈ pwkMat.designated ∨ b ∈ pwkMat.designated := by
  cases a <;> cases b <;> simp

/-- Designation of negated Weak Kleene disjunction in `pwkMat`. -/
theorem pwk_not_orTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.not (WeakKleeneVal.or a b) ∈ pwkMat.designated ↔
      WeakKleeneVal.or a b ≠ .t := by
  cases a <;> cases b <;> simp

/-- Designation of Weak Kleene conjunction in `pwkMat`. -/
theorem pwk_andTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.and a b ∈ pwkMat.designated ↔
      (a = .u ∨ b = .u ∨ (a = .t ∧ b = .t)) := by
  cases a <;> cases b <;> simp

/-- Designation of negated Weak Kleene conjunction in `pwkMat`. -/
theorem pwk_not_andTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.not (WeakKleeneVal.and a b) ∈ pwkMat.designated ↔
      a.not ∈ pwkMat.designated ∨ b.not ∈ pwkMat.designated := by
  cases a <;> cases b <;> simp

private lemma pwk_exists_pair_iff {α : Type*} (a b : α) (Q : α → Prop) :
    (∃ δ ∈ ({a, b} : Set α), Q δ) ↔ Q a ∨ Q b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]

/-- Soundness of `rPwk p q` with respect to `pwkMat`. -/
theorem rPwk_soundForMatrix (p q : P) : (rPwk p q).SoundForMatrix pwkMat := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [LogicalMatrix.setSetRel_iff] <;> intro v hv
  · rw [rPwkRule1_eq, pwk_exists_pair_iff]
    simp only [Term.realize_var, realize_notTerm_wk, mem_pwkMat_designated_iff]
    cases v p <;> simp
  · refine ⟨_, Set.mem_singleton _, ?_⟩
    simpa only [realize_notTerm_wk, WeakKleeneVal.not_not] using hv _ (Set.mem_singleton _)
  · refine ⟨_, Set.mem_singleton _, ?_⟩
    simpa only [realize_notTerm_wk, WeakKleeneVal.not_not] using hv _ (Set.mem_singleton _)
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_andTerm_wk, Term.realize_var, pwk_andTerm_designated_iff] at h1 h2 ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule5_eq, pwk_exists_pair_iff]
    simp only [realize_andTerm_wk, Term.realize_var, mem_pwkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule6_eq, pwk_exists_pair_iff]
    simp only [realize_andTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule7_eq, pwk_exists_pair_iff]
    simp only [realize_andTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule8_eq, pwk_exists_pair_iff]
    simpa only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      pwk_not_andTerm_designated_iff] using h
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [Term.realize_var, realize_notTerm_wk, realize_andTerm_wk,
      mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      pwk_not_andTerm_designated_iff] at h ⊢
    exact Or.inl h
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [Term.realize_var, realize_notTerm_wk, realize_andTerm_wk,
      mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      pwk_not_andTerm_designated_iff] at h ⊢
    exact Or.inr h
  · have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_orTerm_wk, Term.realize_var, pwk_orTerm_designated_iff] at h ⊢
    exact Or.inl h
  · have h := hv _ (Set.mem_singleton _)
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_orTerm_wk, Term.realize_var, pwk_orTerm_designated_iff] at h ⊢
    exact Or.inr h
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule15_eq, pwk_exists_pair_iff]
    simpa only [realize_orTerm_wk, Term.realize_var, pwk_orTerm_designated_iff] using h
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule16_eq, pwk_exists_pair_iff]
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule17_eq, pwk_exists_pair_iff]
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (Set.mem_singleton _)
    rw [rPwkRule18_eq, pwk_exists_pair_iff]
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [Term.realize_var, realize_notTerm_wk, realize_orTerm_wk,
      mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [Term.realize_var, realize_notTerm_wk, realize_orTerm_wk,
      mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all

private lemma pwk_not_case {P : Type*} {p q : P}
    {S₀ S T : Set (sigInfec.Term P)}
    (hS₀_S : ∀ {χ}, χ ∈ S₀ → χ ∈ S) (hnot_S : ∀ {χ}, χ ∈ S₀ → notTerm χ ∈ S)
    (hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T)
    {v : P → WeakKleeneVal} {φ : sigInfec.Term P} (hφS₀ : notTerm φ ∈ S₀)
    (hφsub : φ ∈ S₀)
    (ihA : φ.realize v ∈ pwkMat.designated ↔ φ ∈ T)
    (ihB : (φ.realize v).not ∈ pwkMat.designated ↔ notTerm φ ∈ T) :
    ((notTerm φ).realize v ∈ pwkMat.designated ↔ notTerm φ ∈ T) ∧
      (((notTerm φ).realize v).not ∈ pwkMat.designated ↔ notTerm (notTerm φ) ∈ T) := by
  refine ⟨ihB, ?_⟩
  simp only [realize_notTerm_wk, WeakKleeneVal.not_not, ihA]
  constructor
  · intro hφT
    simpa only [subst_notTerm, subst_var_eq] using
      hc11 (rPwkRule2 p)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl (fun _ ↦ φ)
        (by simpa only [subst_var_eq] using hφT)
        (by simpa only [subst_notTerm, subst_var_eq] using hnot_S hφS₀)
  · intro hnφT
    simpa only [subst_var_eq] using
      hc11 (rPwkRule3 p)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl (fun _ ↦ φ)
        (by simpa only [subst_notTerm, subst_var_eq] using hnφT)
        (by simpa only [subst_var_eq] using hS₀_S hφsub)

private lemma pwk_and_case {P : Type*} {p q : P} (hpq : p ≠ q)
    {S₀ S T : Set (sigInfec.Term P)}
    (hS₀_S : ∀ {χ}, χ ∈ S₀ → χ ∈ S) (hnot_S : ∀ {χ}, χ ∈ S₀ → notTerm χ ∈ S)
    (hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T)
    (hc21 : ∀ (r : SetSetRule sigInfec P) {a₁ a₂ b : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a₁, a₂} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a₁.subst σ ∈ T → a₂.subst σ ∈ T → b.subst σ ∈ S →
      b.subst σ ∈ T)
    (hc12 : ∀ (r : SetSetRule sigInfec P) {a b₁ b₂ : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a} → r.conclusions = {b₁, b₂} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b₁.subst σ ∈ S → b₂.subst σ ∈ S →
      b₁.subst σ ∈ T ∨ b₂.subst σ ∈ T)
    {v : P → WeakKleeneVal} {φ ψ : sigInfec.Term P}
    (hφS₀ : andTerm φ ψ ∈ S₀) (hφsub : φ ∈ S₀) (hψsub : ψ ∈ S₀)
    (ihφA : φ.realize v ∈ pwkMat.designated ↔ φ ∈ T)
    (ihφB : (φ.realize v).not ∈ pwkMat.designated ↔ notTerm φ ∈ T)
    (ihψA : ψ.realize v ∈ pwkMat.designated ↔ ψ ∈ T)
    (ihψB : (ψ.realize v).not ∈ pwkMat.designated ↔ notTerm ψ ∈ T) :
    ((andTerm φ ψ).realize v ∈ pwkMat.designated ↔ andTerm φ ψ ∈ T) ∧
      (((andTerm φ ψ).realize v).not ∈ pwkMat.designated ↔ notTerm (andTerm φ ψ) ∈ T) := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then φ else ψ
  have hσp : σ p = φ := by simp only [σ, ↓reduceIte]
  have hσq : σ q = ψ := by simp only [σ, hpq.symm, ↓reduceIte]
  constructor
  · simp only [realize_andTerm_wk, pwk_andTerm_designated_iff]
    constructor
    · rintro (hxu | hyu | ⟨hxt, hyt⟩)
      · have h1 := hc21 (rPwkRule9 p q)
          (by
            simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
              or_true])
          rfl rfl σ
          (by simpa only [subst_var_eq, hσp] using ihφA.mp (by rw [hxu]; simp))
          (by simpa only [subst_notTerm, subst_var_eq, hσp] using ihφB.mp (by rw [hxu]; simp))
          (by simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
        simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using h1
      · have h1 := hc21 (rPwkRule11 p q)
          (by
            simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
              or_true])
          rfl rfl σ
          (by simpa only [subst_var_eq, hσq] using ihψA.mp (by rw [hyu]; simp))
          (by simpa only [subst_notTerm, subst_var_eq, hσq] using ihψB.mp (by rw [hyu]; simp))
          (by simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
        simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using h1
      · have h1 := hc21 (rPwkRule4 p q)
          (by
            simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
              or_true])
          rfl rfl σ
          (by simpa only [subst_var_eq, hσp] using ihφA.mp (by rw [hxt]; simp))
          (by simpa only [subst_var_eq, hσq] using ihψA.mp (by rw [hyt]; simp))
          (by simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
        simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using h1
    · intro handT
      have handS' : (andTerm (Term.var p) (Term.var q)).subst σ ∈ T := by
        simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using handT
      have h5 := hc12 (rPwkRule5 p q)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl σ
        handS'
        (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
        (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
      have h6 := hc12 (rPwkRule6 p q)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl σ
        handS'
        (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
        (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnot_S hψsub)
      have h7 := hc12 (rPwkRule7 p q)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl σ
        handS'
        (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnot_S hφsub)
        (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
      simp only [subst_notTerm, subst_var_eq, hσp, hσq] at h5 h6 h7
      cases hx : φ.realize v <;> cases hy : ψ.realize v
      · rcases h5 with h | h <;>
          [exact absurd (ihφA.mpr h) (by simp [hx]);
           exact absurd (ihψA.mpr h) (by simp [hy])]
      · exact Or.inr (Or.inl rfl)
      · rcases h6 with h | h <;>
          [exact absurd (ihφA.mpr h) (by simp [hx]);
           exact absurd (ihψB.mpr h) (by simp [hy])]
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · rcases h7 with h | h <;>
          [exact absurd (ihφB.mpr h) (by simp [hx]);
           exact absurd (ihψA.mpr h) (by simp [hy])]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · simp only [realize_andTerm_wk, pwk_not_andTerm_designated_iff, ihφB, ihψB]
    constructor
    · rintro (hnp | hnq)
      · simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
          hc11 (rPwkRule10 p q)
            (by
              simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
                or_true])
            rfl rfl σ
            (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnp)
            (by simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
              hnot_S hφS₀)
      · simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
          hc11 (rPwkRule12 p q)
            (by
              simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
                or_true])
            rfl rfl σ
            (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnq)
            (by simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
              hnot_S hφS₀)
    · intro hnandT
      simpa only [subst_notTerm, subst_var_eq, hσp, hσq] using
        hc12 (rPwkRule8 p q)
          (by
            simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
              or_true])
          rfl rfl σ
          (by simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using hnandT)
          (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnot_S hφsub)
          (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnot_S hψsub)

private lemma pwk_or_case {P : Type*} {p q : P} (hpq : p ≠ q)
    {S₀ S T : Set (sigInfec.Term P)}
    (hS₀_S : ∀ {χ}, χ ∈ S₀ → χ ∈ S) (hnot_S : ∀ {χ}, χ ∈ S₀ → notTerm χ ∈ S)
    (hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T)
    (hc21 : ∀ (r : SetSetRule sigInfec P) {a₁ a₂ b : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a₁, a₂} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a₁.subst σ ∈ T → a₂.subst σ ∈ T → b.subst σ ∈ S →
      b.subst σ ∈ T)
    (hc12 : ∀ (r : SetSetRule sigInfec P) {a b₁ b₂ : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a} → r.conclusions = {b₁, b₂} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b₁.subst σ ∈ S → b₂.subst σ ∈ S →
      b₁.subst σ ∈ T ∨ b₂.subst σ ∈ T)
    (hr1 : ∀ {χ : sigInfec.Term P}, χ ∈ S₀ → χ ∈ T ∨ notTerm χ ∈ T)
    {v : P → WeakKleeneVal} {φ ψ : sigInfec.Term P}
    (hφS₀ : orTerm φ ψ ∈ S₀) (hφsub : φ ∈ S₀) (hψsub : ψ ∈ S₀)
    (ihφA : φ.realize v ∈ pwkMat.designated ↔ φ ∈ T)
    (ihφB : (φ.realize v).not ∈ pwkMat.designated ↔ notTerm φ ∈ T)
    (ihψA : ψ.realize v ∈ pwkMat.designated ↔ ψ ∈ T)
    (ihψB : (ψ.realize v).not ∈ pwkMat.designated ↔ notTerm ψ ∈ T) :
    ((orTerm φ ψ).realize v ∈ pwkMat.designated ↔ orTerm φ ψ ∈ T) ∧
      (((orTerm φ ψ).realize v).not ∈ pwkMat.designated ↔ notTerm (orTerm φ ψ) ∈ T) := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then φ else ψ
  have hσp : σ p = φ := by simp only [σ, ↓reduceIte]
  have hσq : σ q = ψ := by simp only [σ, hpq.symm, ↓reduceIte]
  constructor
  · simp only [realize_orTerm_wk, pwk_orTerm_designated_iff, ihφA, ihψA]
    constructor
    · rintro (h1 | h2)
      · simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using
          hc11 (rPwkRule13 p q)
            (by
              simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
                or_true])
            rfl rfl σ
            (by simpa only [subst_var_eq, hσp] using h1)
            (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
      · simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using
          hc11 (rPwkRule14 p q)
            (by
              simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
                or_true])
            rfl rfl σ
            (by simpa only [subst_var_eq, hσq] using h2)
            (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
    · intro horT
      simpa only [subst_var_eq, hσp, hσq] using
        hc12 (rPwkRule15 p q)
          (by
            simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
              or_true])
          rfl rfl σ
          (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using horT)
          (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
          (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
  · simp only [realize_orTerm_wk, pwk_not_orTerm_designated_iff]
    constructor
    · intro hne
      have h19 : φ ∈ T → notTerm φ ∈ T → notTerm (orTerm φ ψ) ∈ T := fun h1 h2 ↦ by
        simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
          hc21 (rPwkRule19 p q)
            (by
              simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
                or_true])
            rfl rfl σ
            (by simpa only [subst_var_eq, hσp] using h1)
            (by simpa only [subst_notTerm, subst_var_eq, hσp] using h2)
            (by simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
              hnot_S hφS₀)
      have h20 : ψ ∈ T → notTerm ψ ∈ T → notTerm (orTerm φ ψ) ∈ T := fun h1 h2 ↦ by
        simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
          hc21 (rPwkRule20 p q)
            (by
              simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
            rfl rfl σ
            (by simpa only [subst_var_eq, hσq] using h1)
            (by simpa only [subst_notTerm, subst_var_eq, hσq] using h2)
            (by simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
              hnot_S hφS₀)
      cases hx : φ.realize v <;> cases hy : ψ.realize v
      · rcases hr1 hφS₀ with horT | hnorT
        · have h15 := hc12 (rPwkRule15 p q)
            (by
              simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
                or_true])
            rfl rfl σ
            (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using horT)
            (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
            (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
          simp only [subst_var_eq, hσp, hσq] at h15
          rcases h15 with h | h <;>
            [exact absurd (ihφA.mpr h) (by simp [hx]);
             exact absurd (ihψA.mpr h) (by simp [hy])]
        · exact hnorT
      · exact h20 (ihψA.mp (by simp [hy])) (ihψB.mp (by simp [hy]))
      · exact False.elim (hne (by simp [hx, hy]))
      · exact h19 (ihφA.mp (by simp [hx])) (ihφB.mp (by simp [hx]))
      · exact h19 (ihφA.mp (by simp [hx])) (ihφB.mp (by simp [hx]))
      · exact h19 (ihφA.mp (by simp [hx])) (ihφB.mp (by simp [hx]))
      · exact False.elim (hne (by simp [hx, hy]))
      · exact h20 (ihψA.mp (by simp [hy])) (ihψB.mp (by simp [hy]))
      · exact False.elim (hne (by simp [hx, hy]))
    · intro hnorT
      have hnorS' : (notTerm (orTerm (Term.var p) (Term.var q))).subst σ ∈ T := by
        simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using hnorT
      have h16 := hc12 (rPwkRule16 p q)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl σ
        hnorS'
        (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
        (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnot_S hψsub)
      have h17 := hc12 (rPwkRule17 p q)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl σ
        hnorS'
        (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnot_S hφsub)
        (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
      have h18 := hc12 (rPwkRule18 p q)
        (by
          simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
            or_true])
        rfl rfl σ
        hnorS'
        (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnot_S hφsub)
        (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnot_S hψsub)
      simp only [subst_notTerm, subst_var_eq, hσp, hσq] at h16 h17 h18
      cases hx : φ.realize v <;> cases hy : ψ.realize v
      · simp
      · simp
      · rcases h16 with h | h <;>
          [exact absurd (ihφA.mpr h) (by simp [hx]);
           exact absurd (ihψB.mpr h) (by simp [hy])]
      · simp
      · simp
      · simp
      · rcases h17 with h | h <;>
          [exact absurd (ihφB.mpr h) (by simp [hx]);
           exact absurd (ihψA.mpr h) (by simp [hy])]
      · simp
      · rcases h18 with h | h <;>
          [exact absurd (ihφB.mpr h) (by simp [hx]);
           exact absurd (ihψB.mpr h) (by simp [hy])]

/-- `{p, ¬p}`-analytic completeness of `rPwk p q` for `pwkMat.setSetRel P`. -/
theorem rPwk_provableIn_theta_of_pwkMat {p q : P} (hpq : p ≠ q)
    {Γ Δ : Set (sigInfec.Term P)} (hM : pwkMat.setSetRel P Γ Δ) :
    SetSetProvableIn (rPwk p q) (Term.sepSubtermClosure thetaPwkBk (Γ ∪ Δ)) Γ Δ := by
  classical
  let S₀ := Term.setSubtermClosure (Γ ∪ Δ)
  let S := Term.sepSubtermClosure thetaPwkBk (Γ ∪ Δ)
  have hS₀_S : ∀ {χ : sigInfec.Term P}, χ ∈ S₀ → χ ∈ S := fun h ↦
    Term.setSubtermClosure_subset_sepSubtermClosure thetaPwkBk (Γ ∪ Δ) h
  have hnot_S : ∀ {χ : sigInfec.Term P}, χ ∈ S₀ → notTerm χ ∈ S := fun {χ} h ↦
    Or.inr ⟨notTerm (Term.var ()), (mem_thetaPwkBk_iff _).mpr (Or.inr rfl), χ, h, by
      simp only [Term.applyUnary_def, subst_notTerm, subst_var_eq]⟩
  have hΓS : Γ ⊆ S := fun _ h ↦ hS₀_S (Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inl h))
  have hΔS : Δ ⊆ S := fun _ h ↦ hS₀_S (Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inr h))
  by_contra hnot
  obtain ⟨T, F, hΓT, _, hΔF, _, hdisj, _, hclosed⟩ :=
    exists_partition_of_not_setSetProvableIn (rPwk_isFinitary p q) hΓS hΔS hnot
  have hnot_mem : ∀ {φ : sigInfec.Term P}, φ ∈ T → φ ∈ F → False := fun hT hF ↦
    Set.notMem_empty _ (hdisj ▸ Set.mem_inter hT hF)
  have hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T := by
    intro r a b hr hp hc σ ha hbS
    rcases hclosed r hr σ (fun γ hγ ↦ by rw [hp, Set.mem_singleton_iff] at hγ; exact hγ ▸ ha)
      (fun δ hδ ↦ by rw [hc, Set.mem_singleton_iff] at hδ; exact hδ ▸ hbS) with ⟨δ, hδ, hδT⟩
    rw [hc, Set.mem_singleton_iff] at hδ
    exact hδ ▸ hδT
  have hc21 : ∀ (r : SetSetRule sigInfec P) {a₁ a₂ b : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a₁, a₂} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a₁.subst σ ∈ T → a₂.subst σ ∈ T → b.subst σ ∈ S →
      b.subst σ ∈ T := by
    intro r a₁ a₂ b hr hp hc σ ha₁ ha₂ hbS
    rcases hclosed r hr σ (fun γ hγ ↦ by
        rw [hp, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
        rcases hγ with rfl | rfl <;> assumption)
      (fun δ hδ ↦ by rw [hc, Set.mem_singleton_iff] at hδ; exact hδ ▸ hbS) with ⟨δ, hδ, hδT⟩
    rw [hc, Set.mem_singleton_iff] at hδ
    exact hδ ▸ hδT
  have hc12 : ∀ (r : SetSetRule sigInfec P) {a b₁ b₂ : sigInfec.Term P},
      r ∈ (rPwk p q).schemas → r.premises = {a} → r.conclusions = {b₁, b₂} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b₁.subst σ ∈ S → b₂.subst σ ∈ S →
      b₁.subst σ ∈ T ∨ b₂.subst σ ∈ T := by
    intro r a b₁ b₂ hr hp hc σ ha hb₁S hb₂S
    rcases hclosed r hr σ (fun γ hγ ↦ by rw [hp, Set.mem_singleton_iff] at hγ; exact hγ ▸ ha)
      (fun δ hδ ↦ by
        rw [hc, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
        rcases hδ with rfl | rfl <;> assumption) with ⟨δ, hδ, hδT⟩
    rw [hc, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl
    · exact Or.inl hδT
    · exact Or.inr hδT
  have hr1 : ∀ {φ : sigInfec.Term P}, φ ∈ S₀ → φ ∈ T ∨ notTerm φ ∈ T := by
    intro φ hφ
    rcases hclosed (rPwkRule1 p)
      (by simp only [rPwk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or])
      (fun _ ↦ φ)
      (fun _ h ↦ False.elim (Set.notMem_empty _ h))
      (fun δ hδ ↦ by
        rw [rPwkRule1_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
        rcases hδ with rfl | rfl
        · simpa only [subst_var_eq] using hS₀_S hφ
        · simpa only [subst_notTerm, subst_var_eq] using hnot_S hφ) with ⟨δ, hδ, hδT⟩
    rw [rPwkRule1_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl
    · exact Or.inl (by simpa only [subst_var_eq] using hδT)
    · exact Or.inr (by simpa only [subst_notTerm, subst_var_eq] using hδT)
  let v : P → WeakKleeneVal := fun x ↦
    if Term.var x ∈ T then (if notTerm (Term.var x) ∈ T then .u else .t) else .f
  have hv_iff : ∀ φ : sigInfec.Term P, φ ∈ S₀ →
      (φ.realize v ∈ pwkMat.designated ↔ φ ∈ T) ∧
        ((φ.realize v).not ∈ pwkMat.designated ↔ notTerm φ ∈ T) := by
    intro φ
    induction φ using sigInfec_term_ind with
    | var x =>
      intro hφ
      rw [Term.realize_var]
      dsimp only [v]
      split_ifs with hx hnx
      · simp [hx, hnx]
      · simp [hx, hnx]
      · have hnxT : notTerm (Term.var x) ∈ T := (hr1 hφ).resolve_left hx
        simp [hx, hnxT]
    | not φ ih =>
      intro hφS₀
      have hφsub : φ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_notTerm_iff.mpr (Or.inr (Term.isSubterm_refl _))) hφS₀
      obtain ⟨ihA, ihB⟩ := ih hφsub
      exact pwk_not_case hS₀_S hnot_S hc11 hφS₀ hφsub ihA ihB
    | and φ ψ ihφ ihψ =>
      intro hφS₀
      have hφsub : φ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_andTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _)))) hφS₀
      have hψsub : ψ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_andTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _)))) hφS₀
      obtain ⟨ihφA, ihφB⟩ := ihφ hφsub
      obtain ⟨ihψA, ihψB⟩ := ihψ hψsub
      exact pwk_and_case hpq hS₀_S hnot_S hc11 hc21 hc12 hφS₀ hφsub hψsub ihφA ihφB ihψA ihψB
    | or φ ψ ihφ ihψ =>
      intro hφS₀
      have hφsub : φ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_orTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _)))) hφS₀
      have hψsub : ψ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_orTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _)))) hφS₀
      obtain ⟨ihφA, ihφB⟩ := ihφ hφsub
      obtain ⟨ihψA, ihψB⟩ := ihψ hψsub
      exact pwk_or_case hpq hS₀_S hnot_S hc11 hc21 hc12 hr1 hφS₀ hφsub hψsub ihφA ihφB ihψA ihψB
  rw [LogicalMatrix.setSetRel_iff] at hM
  obtain ⟨δ, hδΔ, hδD⟩ := hM v fun γ hγ ↦
    (hv_iff γ (Term.subset_setSubtermClosure _ (Or.inl hγ))).1.mpr (hΓT hγ)
  have hδT : δ ∈ T := (hv_iff δ (Term.subset_setSubtermClosure _ (Or.inr hδΔ))).1.mp hδD
  exact hnot_mem hδT (hΔF hδΔ)

/-- **Analyticity and Completeness of $\mathsf{R}_{\mathbf{PWK}}$** (`pwk.tex`):
`rPwk p q` is $\Theta$-analytic for $\Theta = \{p, \neg p\}$ and axiomatizes `pwkMat.setSetRel P`.
-/
theorem rPwk_isThetaAnalytic_and_complete {p q : P} (hpq : p ≠ q) :
    (rPwk p q).IsThetaAnalytic thetaPwkBk ∧ SetSetProvable (rPwk p q) = pwkMat.setSetRel P := by
  have hcomp : SetSetProvable (rPwk p q) = pwkMat.setSetRel P := by
    ext Γ Δ
    constructor
    · exact SetSetCalculus.sound (rPwk_soundForMatrix p q)
    · intro hM
      obtain ⟨d⟩ := rPwk_provableIn_theta_of_pwkMat hpq hM
      exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩
  refine ⟨?_, hcomp⟩
  intro Γ Δ hprov
  have hM : pwkMat.setSetRel P Γ Δ := hcomp ▸ hprov
  exact rPwk_provableIn_theta_of_pwkMat hpq hM

/-- $\Theta$-analyticity of `rPwk p q` for $\Theta = \{p, \neg p\}$. -/
theorem rPwk_isThetaAnalytic {p q : P} (hpq : p ≠ q) :
    (rPwk p q).IsThetaAnalytic thetaPwkBk :=
  (rPwk_isThetaAnalytic_and_complete hpq).1

/-- Completeness equation `SetSetProvable (rPwk p q) = pwkMat.setSetRel P`. -/
theorem rPwk_setSetProvable_eq_pwkMat {p q : P} (hpq : p ≠ q) :
    SetSetProvable (rPwk p q) = pwkMat.setSetRel P :=
  (rPwk_isThetaAnalytic_and_complete hpq).2

end PwkSetSet

end WeakKleene
