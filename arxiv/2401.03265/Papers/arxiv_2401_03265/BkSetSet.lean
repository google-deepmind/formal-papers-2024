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
public import Papers.arxiv_2401_03265.PwkSetSet

/-!
# Analytic $\textsc{Set-Set}$ Calculus $\mathsf{R}_{\mathbf{BK}}$ and Matrix Dualization

Formalization of the $\mathsf{R}_{\mathbf{BK}}$ calculus and dualization results in Section 5
(`bk.tex`) of Vitor Greati, Sérgio Marcelino, and Umberto Rivieccio, *Finite Hilbert systems for
Weak Kleene logics* (`arXiv:2401.03265`):

1. **Analytic $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbf{BK}}$**: the twenty-schema calculus
   `rBk p q`, soundness for $\mathbb{M}_{\mathbf{BK}}$, $\{p, \neg p\}$-analyticity
   (`rBk_isThetaAnalytic`), and completeness (`rBk_setSetProvable_eq_bkMat`).
2. **Dualization remark**: explicit term and matrix dualization relating $\mathsf{R}_{\mathbf{PWK}}$
   and $\mathbb{M}_{\mathbf{PWK}}$ to $\mathsf{R}_{\mathbf{BK}}$ and $\mathbb{M}_{\mathbf{BK}}$.

## Main declarations

- `WeakKleene.rBkRule1`, ..., `WeakKleene.rBkRule20`, `WeakKleene.rBk`,
  `WeakKleene.rBk_isFinitary`, `WeakKleene.rBk_finite_schemas`, `WeakKleene.rBk_soundForMatrix`,
  `WeakKleene.rBk_provableIn_theta_of_bkMat`, `WeakKleene.rBk_isThetaAnalytic_and_complete`,
  `WeakKleene.rBk_isThetaAnalytic`, `WeakKleene.rBk_setSetProvable_eq_bkMat`.
- `WeakKleene.dualTerm`, `WeakKleene.DualWeakKleeneVal`, `WeakKleene.dualMat`,
  `WeakKleene.dualizeSetSetRule`, `WeakKleene.dualizeSetSetCalculus`,
  `WeakKleene.rPwk_dualize_eq_rBk`, `WeakKleene.bkMat_setSetRel_iff_pwkMat_dual`.

## Source correspondence

- `bk.tex` (`arXiv:2401.03265`):
  - Definition of $\mathsf{R}_{\mathbf{BK}}$ (`\mathbf{BK}^{\rhd}_1`–`\mathbf{BK}^{\rhd}_{20}`).
  - Theorem establishing $\{p, \neg p\}$-analyticity and
    $\rhd_{\mathsf{R}_{\mathbf{BK}}} = \rhd_{\mathbf{BK}}$.
  - Remark on matrix and calculus dualization from $\mathsf{R}_{\mathbf{PWK}}$.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

/-! ### Analytic Set-Set Calculus $\mathsf{R}_{\mathbf{BK}}$ (`bk.tex`) -/

section BkSetSet

variable {P : Type*}

/-- Rule $\mathbf{BK}^{\rhd}_1$: $\{p, \neg p\} / \varnothing$ (discontinuation $\star$). -/
def rBkRule1 (p : P) : SetSetRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var p)}
  conclusions := ∅

/-- Rule $\mathbf{BK}^{\rhd}_2$: $\{p\} / \{\neg\neg p\}$. -/
def rBkRule2 (p : P) : SetSetRule sigInfec P where
  premises := {Term.var p}
  conclusions := {notTerm (notTerm (Term.var p))}

/-- Rule $\mathbf{BK}^{\rhd}_3$: $\{\neg\neg p\} / \{p\}$. -/
def rBkRule3 (p : P) : SetSetRule sigInfec P where
  premises := {notTerm (notTerm (Term.var p))}
  conclusions := {Term.var p}

/-- Rule $\mathbf{BK}^{\rhd}_4$: $\{p, q\} / \{p \land q\}$. -/
def rBkRule4 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, Term.var q}
  conclusions := {andTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{BK}^{\rhd}_5$: $\{\neg p, \neg q\} / \{\neg(p \land q)\}$. -/
def rBkRule5 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (Term.var p), notTerm (Term.var q)}
  conclusions := {notTerm (andTerm (Term.var p) (Term.var q))}

/-- Rule $\mathbf{BK}^{\rhd}_6$: $\{\neg p, q\} / \{\neg(p \land q)\}$. -/
def rBkRule6 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (Term.var p), Term.var q}
  conclusions := {notTerm (andTerm (Term.var p) (Term.var q))}

/-- Rule $\mathbf{BK}^{\rhd}_7$: $\{p, \neg q\} / \{\neg(p \land q)\}$. -/
def rBkRule7 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var q)}
  conclusions := {notTerm (andTerm (Term.var p) (Term.var q))}

/-- Rule $\mathbf{BK}^{\rhd}_8$: $\{\neg(p \land q)\} / \{\neg p, p\}$. -/
def rBkRule8 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (andTerm (Term.var p) (Term.var q))}
  conclusions := {notTerm (Term.var p), Term.var p}

/-- Rule $\mathbf{BK}^{\rhd}_9$: $\{\neg(p \land q)\} / \{\neg q, q\}$. -/
def rBkRule9 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (andTerm (Term.var p) (Term.var q))}
  conclusions := {notTerm (Term.var q), Term.var q}

/-- Rule $\mathbf{BK}^{\rhd}_{10}$: $\{p \land q\} / \{p\}$. -/
def rBkRule10 (p q : P) : SetSetRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p}

/-- Rule $\mathbf{BK}^{\rhd}_{11}$: $\{p \land q\} / \{q\}$. -/
def rBkRule11 (p q : P) : SetSetRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var q}

/-- Rule $\mathbf{BK}^{\rhd}_{12}$: $\{\neg p, \neg q\} / \{\neg(p \lor q)\}$. -/
def rBkRule12 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (Term.var p), notTerm (Term.var q)}
  conclusions := {notTerm (orTerm (Term.var p) (Term.var q))}

/-- Rule $\mathbf{BK}^{\rhd}_{13}$: $\{\neg(p \lor q)\} / \{\neg p\}$. -/
def rBkRule13 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (orTerm (Term.var p) (Term.var q))}
  conclusions := {notTerm (Term.var p)}

/-- Rule $\mathbf{BK}^{\rhd}_{14}$: $\{\neg(p \lor q)\} / \{\neg q\}$. -/
def rBkRule14 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (orTerm (Term.var p) (Term.var q))}
  conclusions := {notTerm (Term.var q)}

/-- Rule $\mathbf{BK}^{\rhd}_{15}$: $\{p \lor q\} / \{p, \neg p\}$. -/
def rBkRule15 (p q : P) : SetSetRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p, notTerm (Term.var p)}

/-- Rule $\mathbf{BK}^{\rhd}_{16}$: $\{p \lor q\} / \{q, \neg q\}$. -/
def rBkRule16 (p q : P) : SetSetRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var q, notTerm (Term.var q)}

/-- Rule $\mathbf{BK}^{\rhd}_{17}$: $\{\neg p, q\} / \{p \lor q\}$. -/
def rBkRule17 (p q : P) : SetSetRule sigInfec P where
  premises := {notTerm (Term.var p), Term.var q}
  conclusions := {orTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{BK}^{\rhd}_{18}$: $\{p, \neg q\} / \{p \lor q\}$. -/
def rBkRule18 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var q)}
  conclusions := {orTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{BK}^{\rhd}_{19}$: $\{p, q\} / \{p \lor q\}$. -/
def rBkRule19 (p q : P) : SetSetRule sigInfec P where
  premises := {Term.var p, Term.var q}
  conclusions := {orTerm (Term.var p) (Term.var q)}

/-- Rule $\mathbf{BK}^{\rhd}_{20}$: $\{p \lor q\} / \{p, q\}$. -/
def rBkRule20 (p q : P) : SetSetRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusions := {Term.var p, Term.var q}

@[simp]
theorem rBkRule1_eq (p : P) :
    rBkRule1 p = ⟨{Term.var p, notTerm (Term.var p)}, ∅⟩ := rfl

@[simp]
theorem rBkRule2_eq (p : P) :
    rBkRule2 p = ⟨{Term.var p}, {notTerm (notTerm (Term.var p))}⟩ := rfl

@[simp]
theorem rBkRule3_eq (p : P) :
    rBkRule3 p = ⟨{notTerm (notTerm (Term.var p))}, {Term.var p}⟩ := rfl

@[simp]
theorem rBkRule4_eq (p q : P) :
    rBkRule4 p q = ⟨{Term.var p, Term.var q}, {andTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rBkRule5_eq (p q : P) :
    rBkRule5 p q =
      ⟨{notTerm (Term.var p), notTerm (Term.var q)},
        {notTerm (andTerm (Term.var p) (Term.var q))}⟩ := rfl

@[simp]
theorem rBkRule6_eq (p q : P) :
    rBkRule6 p q =
      ⟨{notTerm (Term.var p), Term.var q},
        {notTerm (andTerm (Term.var p) (Term.var q))}⟩ := rfl

@[simp]
theorem rBkRule7_eq (p q : P) :
    rBkRule7 p q =
      ⟨{Term.var p, notTerm (Term.var q)},
        {notTerm (andTerm (Term.var p) (Term.var q))}⟩ := rfl

@[simp]
theorem rBkRule8_eq (p q : P) :
    rBkRule8 p q =
      ⟨{notTerm (andTerm (Term.var p) (Term.var q))}, {notTerm (Term.var p), Term.var p}⟩ := rfl

@[simp]
theorem rBkRule9_eq (p q : P) :
    rBkRule9 p q =
      ⟨{notTerm (andTerm (Term.var p) (Term.var q))}, {notTerm (Term.var q), Term.var q}⟩ := rfl

@[simp]
theorem rBkRule10_eq (p q : P) :
    rBkRule10 p q = ⟨{andTerm (Term.var p) (Term.var q)}, {Term.var p}⟩ := rfl

@[simp]
theorem rBkRule11_eq (p q : P) :
    rBkRule11 p q = ⟨{andTerm (Term.var p) (Term.var q)}, {Term.var q}⟩ := rfl

@[simp]
theorem rBkRule12_eq (p q : P) :
    rBkRule12 p q =
      ⟨{notTerm (Term.var p), notTerm (Term.var q)},
        {notTerm (orTerm (Term.var p) (Term.var q))}⟩ := rfl

@[simp]
theorem rBkRule13_eq (p q : P) :
    rBkRule13 p q =
      ⟨{notTerm (orTerm (Term.var p) (Term.var q))}, {notTerm (Term.var p)}⟩ := rfl

@[simp]
theorem rBkRule14_eq (p q : P) :
    rBkRule14 p q =
      ⟨{notTerm (orTerm (Term.var p) (Term.var q))}, {notTerm (Term.var q)}⟩ := rfl

@[simp]
theorem rBkRule15_eq (p q : P) :
    rBkRule15 p q = ⟨{orTerm (Term.var p) (Term.var q)}, {Term.var p, notTerm (Term.var p)}⟩ := rfl

@[simp]
theorem rBkRule16_eq (p q : P) :
    rBkRule16 p q = ⟨{orTerm (Term.var p) (Term.var q)}, {Term.var q, notTerm (Term.var q)}⟩ := rfl

@[simp]
theorem rBkRule17_eq (p q : P) :
    rBkRule17 p q = ⟨{notTerm (Term.var p), Term.var q}, {orTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rBkRule18_eq (p q : P) :
    rBkRule18 p q = ⟨{Term.var p, notTerm (Term.var q)}, {orTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rBkRule19_eq (p q : P) :
    rBkRule19 p q = ⟨{Term.var p, Term.var q}, {orTerm (Term.var p) (Term.var q)}⟩ := rfl

@[simp]
theorem rBkRule20_eq (p q : P) :
    rBkRule20 p q = ⟨{orTerm (Term.var p) (Term.var q)}, {Term.var p, Term.var q}⟩ := rfl

/-- The twenty-schema $\textsc{Set-Set}$ Hilbert calculus $\mathsf{R}_{\mathbf{BK}}$
(`bk.tex`, Definition of $\mathsf{R}_{\mathbf{BK}}$). -/
def rBk (p q : P) : SetSetCalculus sigInfec P where
  schemas :=
    {rBkRule1 p, rBkRule2 p, rBkRule3 p, rBkRule4 p q, rBkRule5 p q,
      rBkRule6 p q, rBkRule7 p q, rBkRule8 p q, rBkRule9 p q, rBkRule10 p q,
      rBkRule11 p q, rBkRule12 p q, rBkRule13 p q, rBkRule14 p q, rBkRule15 p q,
      rBkRule16 p q, rBkRule17 p q, rBkRule18 p q, rBkRule19 p q, rBkRule20 p q}

/-- Definitional characterization of the rule schemas of `rBk p q`. -/
theorem rBk_schemas_def (p q : P) :
    (rBk p q).schemas =
      {rBkRule1 p, rBkRule2 p, rBkRule3 p, rBkRule4 p q, rBkRule5 p q,
        rBkRule6 p q, rBkRule7 p q, rBkRule8 p q, rBkRule9 p q, rBkRule10 p q,
        rBkRule11 p q, rBkRule12 p q, rBkRule13 p q, rBkRule14 p q, rBkRule15 p q,
        rBkRule16 p q, rBkRule17 p q, rBkRule18 p q, rBkRule19 p q, rBkRule20 p q} := rfl

/-- `rBk p q` is finitary. -/
theorem rBk_isFinitary (p q : P) : (rBk p q).IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_empty⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩

/-- `rBk p q` has finitely many rule schemas. -/
theorem rBk_finite_schemas (p q : P) : (rBk p q).schemas.Finite := by
  rw [rBk_schemas_def]
  exact (((((((((((((((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _

/-- Designation of Weak Kleene negation in `bkMat`. -/
theorem bk_notTerm_designated_iff (a : WeakKleeneVal) :
    WeakKleeneVal.not a ∈ bkMat.designated ↔ a = .f := by
  cases a <;> simp

/-- Designation of Weak Kleene conjunction in `bkMat`. -/
theorem bk_andTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.and a b ∈ bkMat.designated ↔ a = .t ∧ b = .t := by
  cases a <;> cases b <;> simp

/-- Designation of negated Weak Kleene conjunction in `bkMat`. -/
theorem bk_not_andTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.not (WeakKleeneVal.and a b) ∈ bkMat.designated ↔
      (a = .f ∧ b ≠ .u) ∨ (a ≠ .u ∧ b = .f) := by
  cases a <;> cases b <;> simp

/-- Designation of Weak Kleene disjunction in `bkMat`. -/
theorem bk_orTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.or a b ∈ bkMat.designated ↔
      (a = .t ∧ b ≠ .u) ∨ (a ≠ .u ∧ b = .t) := by
  cases a <;> cases b <;> simp

/-- Designation of negated Weak Kleene disjunction in `bkMat`. -/
theorem bk_not_orTerm_designated_iff (a b : WeakKleeneVal) :
    WeakKleeneVal.not (WeakKleeneVal.or a b) ∈ bkMat.designated ↔ a = .f ∧ b = .f := by
  cases a <;> cases b <;> simp

private lemma bk_exists_pair_iff {α : Type*} (a b : α) (Q : α → Prop) :
    (∃ δ ∈ ({a, b} : Set α), Q δ) ↔ Q a ∨ Q b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]

/-- Soundness of `rBk p q` with respect to `bkMat`. -/
theorem rBk_soundForMatrix (p q : P) : (rBk p q).SoundForMatrix bkMat := by
  rw [SetSetCalculus.soundForMatrix_iff, rBk_schemas_def]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [LogicalMatrix.setSetRel_iff] <;> intro v hv
  · have h1 := hv _ (by rw [rBkRule1_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule1_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [Term.realize_var, realize_notTerm_wk, mem_bkMat_designated_iff] at h1 h2
    rw [h1] at h2
    cases h2
  · have h := hv _ (by rw [rBkRule2_eq]; exact Set.mem_singleton _)
    rw [rBkRule2_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simpa only [realize_notTerm_wk, WeakKleeneVal.not_not] using h
  · have h := hv _ (by rw [rBkRule3_eq]; exact Set.mem_singleton _)
    rw [rBkRule3_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simpa only [realize_notTerm_wk, WeakKleeneVal.not_not] using h
  · have h1 := hv _ (by rw [rBkRule4_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule4_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule4_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_andTerm_wk, Term.realize_var, mem_bkMat_designated_iff] at h1 h2 ⊢
    rw [h1, h2, WeakKleeneVal.and_t_t]
  · have h1 := hv _ (by rw [rBkRule5_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule5_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule5_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.and_eq_f_iff] at h1 h2 ⊢
    exact Or.inl ⟨h1, by rw [h2]; simp⟩
  · have h1 := hv _ (by rw [rBkRule6_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule6_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule6_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.and_eq_f_iff] at h1 h2 ⊢
    exact Or.inl ⟨h1, by rw [h2]; simp⟩
  · have h1 := hv _ (by rw [rBkRule7_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule7_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule7_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.and_eq_f_iff] at h1 h2 ⊢
    exact Or.inr ⟨by rw [h1]; simp, h2⟩
  · have h := hv _ (by rw [rBkRule8_eq]; exact Set.mem_singleton _)
    rw [rBkRule8_eq, bk_exists_pair_iff]
    simp only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (by rw [rBkRule9_eq]; exact Set.mem_singleton _)
    rw [rBkRule9_eq, bk_exists_pair_iff]
    simp only [realize_notTerm_wk, realize_andTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (by rw [rBkRule10_eq]; exact Set.mem_singleton _)
    rw [rBkRule10_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_andTerm_wk, Term.realize_var, mem_bkMat_designated_iff,
      WeakKleeneVal.and_eq_t_iff] at h ⊢
    exact h.1
  · have h := hv _ (by rw [rBkRule11_eq]; exact Set.mem_singleton _)
    rw [rBkRule11_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_andTerm_wk, Term.realize_var, mem_bkMat_designated_iff,
      WeakKleeneVal.and_eq_t_iff] at h ⊢
    exact h.2
  · have h1 := hv _ (by rw [rBkRule12_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule12_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule12_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.or_eq_f_iff] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · have h := hv _ (by rw [rBkRule13_eq]; exact Set.mem_singleton _)
    rw [rBkRule13_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.or_eq_f_iff] at h ⊢
    exact h.1
  · have h := hv _ (by rw [rBkRule14_eq]; exact Set.mem_singleton _)
    rw [rBkRule14_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.or_eq_f_iff] at h ⊢
    exact h.2
  · have h := hv _ (by rw [rBkRule15_eq]; exact Set.mem_singleton _)
    rw [rBkRule15_eq, bk_exists_pair_iff]
    simp only [realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h := hv _ (by rw [rBkRule16_eq]; exact Set.mem_singleton _)
    rw [rBkRule16_eq, bk_exists_pair_iff]
    simp only [realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff] at h ⊢
    cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (by rw [rBkRule17_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule17_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule17_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.or_eq_t_iff] at h1 h2 ⊢
    exact Or.inr ⟨by rw [h1]; simp, h2⟩
  · have h1 := hv _ (by rw [rBkRule18_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule18_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule18_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_notTerm_wk, realize_orTerm_wk, Term.realize_var,
      mem_bkMat_designated_iff, WeakKleeneVal.not_eq_t_iff, WeakKleeneVal.or_eq_t_iff] at h1 h2 ⊢
    exact Or.inl ⟨h1, by rw [h2]; simp⟩
  · have h1 := hv _ (by rw [rBkRule19_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [rBkRule19_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [rBkRule19_eq]
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [realize_orTerm_wk, Term.realize_var, mem_bkMat_designated_iff,
      WeakKleeneVal.or_eq_t_iff] at h1 h2 ⊢
    exact Or.inl ⟨h1, by rw [h2]; simp⟩
  · have h := hv _ (by rw [rBkRule20_eq]; exact Set.mem_singleton _)
    rw [rBkRule20_eq, bk_exists_pair_iff]
    simp only [realize_orTerm_wk, Term.realize_var, mem_bkMat_designated_iff,
      WeakKleeneVal.or_eq_t_iff] at h ⊢
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2

private lemma bk_not_case {P : Type*} {p q : P}
    {S₀ S T : Set (sigInfec.Term P)}
    (hS₀_S : ∀ {χ}, χ ∈ S₀ → χ ∈ S) (hnot_S : ∀ {χ}, χ ∈ S₀ → notTerm χ ∈ S)
    (hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T)
    {v : P → WeakKleeneVal} {φ : sigInfec.Term P} (hφS₀ : notTerm φ ∈ S₀)
    (hφsub : φ ∈ S₀)
    (ihT : φ.realize v = .t ↔ φ ∈ T)
    (ihF : φ.realize v = .f ↔ notTerm φ ∈ T) :
    ((notTerm φ).realize v = .t ↔ notTerm φ ∈ T) ∧
      ((notTerm φ).realize v = .f ↔ notTerm (notTerm φ) ∈ T) := by
  refine ⟨?_, ?_⟩
  · rw [realize_notTerm_wk, WeakKleeneVal.not_eq_t_iff]
    exact ihF
  · rw [realize_notTerm_wk, WeakKleeneVal.not_eq_f_iff, ihT]
    constructor
    · intro hφT
      simpa only [subst_notTerm, subst_var_eq] using
        hc11 (rBkRule2 p)
          (by simp only [rBk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff,
            true_or, or_true])
          rfl rfl (fun _ ↦ φ)
          (by simpa only [subst_var_eq] using hφT)
          (by simpa only [subst_notTerm, subst_var_eq] using hnot_S hφS₀)
    · intro hnφT
      simpa only [subst_var_eq] using
        hc11 (rBkRule3 p)
          (by simp only [rBk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff,
            true_or, or_true])
          rfl rfl (fun _ ↦ φ)
          (by simpa only [subst_notTerm, subst_var_eq] using hnφT)
          (by simpa only [subst_var_eq] using hS₀_S hφsub)

private lemma bk_and_case {P : Type*} {p q : P} (hpq : p ≠ q)
    {S₀ S T : Set (sigInfec.Term P)}
    (hS₀_S : ∀ {χ}, χ ∈ S₀ → χ ∈ S) (hnot_S : ∀ {χ}, χ ∈ S₀ → notTerm χ ∈ S)
    (hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T)
    (hc21 : ∀ (r : SetSetRule sigInfec P) {a₁ a₂ b : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a₁, a₂} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a₁.subst σ ∈ T → a₂.subst σ ∈ T → b.subst σ ∈ S →
      b.subst σ ∈ T)
    (hc12 : ∀ (r : SetSetRule sigInfec P) {a b₁ b₂ : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a} → r.conclusions = {b₁, b₂} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b₁.subst σ ∈ S → b₂.subst σ ∈ S →
      b₁.subst σ ∈ T ∨ b₂.subst σ ∈ T)
    (hcontra : ∀ {χ : sigInfec.Term P}, χ ∈ T → notTerm χ ∈ T → False)
    {v : P → WeakKleeneVal} {φ ψ : sigInfec.Term P}
    (hφS₀ : andTerm φ ψ ∈ S₀) (hφsub : φ ∈ S₀) (hψsub : ψ ∈ S₀)
    (ihφT : φ.realize v = .t ↔ φ ∈ T)
    (ihφF : φ.realize v = .f ↔ notTerm φ ∈ T)
    (ihψT : ψ.realize v = .t ↔ ψ ∈ T)
    (ihψF : ψ.realize v = .f ↔ notTerm ψ ∈ T) :
    ((andTerm φ ψ).realize v = .t ↔ andTerm φ ψ ∈ T) ∧
      ((andTerm φ ψ).realize v = .f ↔ notTerm (andTerm φ ψ) ∈ T) := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then φ else ψ
  have hσp : σ p = φ := by simp only [σ, ↓reduceIte]
  have hσq : σ q = ψ := by simp only [σ, hpq.symm, ↓reduceIte]
  have hmem : ∀ r₀ ∈ ({rBkRule4 p q, rBkRule5 p q, rBkRule6 p q, rBkRule7 p q,
      rBkRule8 p q, rBkRule9 p q, rBkRule10 p q, rBkRule11 p q} : Set (SetSetRule sigInfec P)),
      r₀ ∈ (rBk p q).schemas := by
    intro r₀ hr₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr₀
    rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [rBk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  constructor
  · rw [realize_andTerm_wk, WeakKleeneVal.and_eq_t_iff, ihφT, ihψT]
    constructor
    · rintro ⟨hφT, hψT⟩
      simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using
        hc21 (rBkRule4 p q) (hmem _ (by simp)) rfl rfl σ
          (by simpa only [subst_var_eq, hσp] using hφT)
          (by simpa only [subst_var_eq, hσq] using hψT)
          (by simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
    · intro handT
      have hand' : (andTerm (Term.var p) (Term.var q)).subst σ ∈ T := by
        simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using handT
      have h10 := hc11 (rBkRule10 p q) (hmem _ (by simp)) rfl rfl σ
        hand' (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
      have h11 := hc11 (rBkRule11 p q) (hmem _ (by simp)) rfl rfl σ
        hand' (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
      simp only [subst_var_eq, hσp, hσq] at h10 h11
      exact ⟨h10, h11⟩
  · rw [realize_andTerm_wk, WeakKleeneVal.and_eq_f_iff]
    constructor
    · rintro (⟨hφf, hψu⟩ | ⟨hφu, hψf⟩)
      · have hnφ : notTerm φ ∈ T := ihφF.mp hφf
        cases hψv : ψ.realize v
        · have hnψ : notTerm ψ ∈ T := ihψF.mp hψv
          simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule5 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnφ)
              (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnψ)
              (by simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
                hnot_S hφS₀)
        · exact False.elim (hψu hψv)
        · have hψt : ψ ∈ T := ihψT.mp hψv
          simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule6 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnφ)
              (by simpa only [subst_var_eq, hσq] using hψt)
              (by simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
                hnot_S hφS₀)
      · have hnψ : notTerm ψ ∈ T := ihψF.mp hψf
        cases hφv : φ.realize v
        · have hnφ : notTerm φ ∈ T := ihφF.mp hφv
          simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule5 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnφ)
              (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnψ)
              (by simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
                hnot_S hφS₀)
        · exact False.elim (hφu hφv)
        · have hφt : φ ∈ T := ihφT.mp hφv
          simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule7 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_var_eq, hσp] using hφt)
              (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnψ)
              (by simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
                hnot_S hφS₀)
    · intro hnandT
      have hnand' : (notTerm (andTerm (Term.var p) (Term.var q))).subst σ ∈ T := by
        simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using hnandT
      have h8 := hc12 (rBkRule8 p q) (hmem _ (by simp)) rfl rfl σ
        hnand'
        (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnot_S hφsub)
        (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
      have h9 := hc12 (rBkRule9 p q) (hmem _ (by simp)) rfl rfl σ
        hnand'
        (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnot_S hψsub)
        (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
      simp only [subst_notTerm, subst_var_eq, hσp, hσq] at h8 h9
      cases hx : φ.realize v <;> cases hy : ψ.realize v
      · exact Or.inl ⟨rfl, by simp⟩
      · rcases h9 with h | h <;>
          [exact absurd (ihψF.mpr h) (by simp [hy]);
           exact absurd (ihψT.mpr h) (by simp [hy])]
      · exact Or.inl ⟨rfl, by simp⟩
      · rcases h8 with h | h <;>
          [exact absurd (ihφF.mpr h) (by simp [hx]);
           exact absurd (ihφT.mpr h) (by simp [hx])]
      · rcases h8 with h | h <;>
          [exact absurd (ihφF.mpr h) (by simp [hx]);
           exact absurd (ihφT.mpr h) (by simp [hx])]
      · rcases h8 with h | h <;>
          [exact absurd (ihφF.mpr h) (by simp [hx]);
           exact absurd (ihφT.mpr h) (by simp [hx])]
      · exact Or.inr ⟨by simp, rfl⟩
      · rcases h9 with h | h <;>
          [exact absurd (ihψF.mpr h) (by simp [hy]);
           exact absurd (ihψT.mpr h) (by simp [hy])]
      · have handT : andTerm φ ψ ∈ T := by
          simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule4 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_var_eq, hσp] using ihφT.mp hx)
              (by simpa only [subst_var_eq, hσq] using ihψT.mp hy)
              (by simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
        exact False.elim (hcontra handT hnandT)

private lemma bk_or_case {P : Type*} {p q : P} (hpq : p ≠ q)
    {S₀ S T : Set (sigInfec.Term P)}
    (hS₀_S : ∀ {χ}, χ ∈ S₀ → χ ∈ S) (hnot_S : ∀ {χ}, χ ∈ S₀ → notTerm χ ∈ S)
    (hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T)
    (hc21 : ∀ (r : SetSetRule sigInfec P) {a₁ a₂ b : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a₁, a₂} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a₁.subst σ ∈ T → a₂.subst σ ∈ T → b.subst σ ∈ S →
      b.subst σ ∈ T)
    (hc12 : ∀ (r : SetSetRule sigInfec P) {a b₁ b₂ : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a} → r.conclusions = {b₁, b₂} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b₁.subst σ ∈ S → b₂.subst σ ∈ S →
      b₁.subst σ ∈ T ∨ b₂.subst σ ∈ T)
    (hcontra : ∀ {χ : sigInfec.Term P}, χ ∈ T → notTerm χ ∈ T → False)
    {v : P → WeakKleeneVal} {φ ψ : sigInfec.Term P}
    (hφS₀ : orTerm φ ψ ∈ S₀) (hφsub : φ ∈ S₀) (hψsub : ψ ∈ S₀)
    (ihφT : φ.realize v = .t ↔ φ ∈ T)
    (ihφF : φ.realize v = .f ↔ notTerm φ ∈ T)
    (ihψT : ψ.realize v = .t ↔ ψ ∈ T)
    (ihψF : ψ.realize v = .f ↔ notTerm ψ ∈ T) :
    ((orTerm φ ψ).realize v = .t ↔ orTerm φ ψ ∈ T) ∧
      ((orTerm φ ψ).realize v = .f ↔ notTerm (orTerm φ ψ) ∈ T) := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then φ else ψ
  have hσp : σ p = φ := by simp only [σ, ↓reduceIte]
  have hσq : σ q = ψ := by simp only [σ, hpq.symm, ↓reduceIte]
  have hmem : ∀ r₀ ∈ ({rBkRule12 p q, rBkRule13 p q, rBkRule14 p q, rBkRule15 p q,
      rBkRule16 p q, rBkRule17 p q, rBkRule18 p q, rBkRule19 p q} : Set (SetSetRule sigInfec P)),
      r₀ ∈ (rBk p q).schemas := by
    intro r₀ hr₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr₀
    rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [rBk_schemas_def, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  constructor
  · rw [realize_orTerm_wk, WeakKleeneVal.or_eq_t_iff]
    constructor
    · rintro (⟨hφt, hψu⟩ | ⟨hφu, hψt⟩)
      · have hφT : φ ∈ T := ihφT.mp hφt
        cases hψv : ψ.realize v
        · have hnψ : notTerm ψ ∈ T := ihψF.mp hψv
          simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule18 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_var_eq, hσp] using hφT)
              (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnψ)
              (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
        · exact False.elim (hψu hψv)
        · have hψT : ψ ∈ T := ihψT.mp hψv
          simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule19 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_var_eq, hσp] using hφT)
              (by simpa only [subst_var_eq, hσq] using hψT)
              (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
      · have hψT : ψ ∈ T := ihψT.mp hψt
        cases hφv : φ.realize v
        · have hnφ : notTerm φ ∈ T := ihφF.mp hφv
          simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule17 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnφ)
              (by simpa only [subst_var_eq, hσq] using hψT)
              (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
        · exact False.elim (hφu hφv)
        · have hφT : φ ∈ T := ihφT.mp hφv
          simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule19 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_var_eq, hσp] using hφT)
              (by simpa only [subst_var_eq, hσq] using hψT)
              (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hS₀_S hφS₀)
    · intro horT
      have hor' : (orTerm (Term.var p) (Term.var q)).subst σ ∈ T := by
        simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using horT
      have h15 := hc12 (rBkRule15 p q) (hmem _ (by simp)) rfl rfl σ
        hor'
        (by simpa only [subst_var_eq, hσp] using hS₀_S hφsub)
        (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnot_S hφsub)
      have h16 := hc12 (rBkRule16 p q) (hmem _ (by simp)) rfl rfl σ
        hor'
        (by simpa only [subst_var_eq, hσq] using hS₀_S hψsub)
        (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnot_S hψsub)
      simp only [subst_notTerm, subst_var_eq, hσp, hσq] at h15 h16
      cases hx : φ.realize v <;> cases hy : ψ.realize v
      · have hnorT : notTerm (orTerm φ ψ) ∈ T := by
          simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
            hc21 (rBkRule12 p q) (hmem _ (by simp)) rfl rfl σ
              (by simpa only [subst_notTerm, subst_var_eq, hσp] using ihφF.mp hx)
              (by simpa only [subst_notTerm, subst_var_eq, hσq] using ihψF.mp hy)
              (by simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
                hnot_S hφS₀)
        exact False.elim (hcontra horT hnorT)
      · rcases h16 with h | h <;>
          [exact absurd (ihψT.mpr h) (by simp [hy]);
           exact absurd (ihψF.mpr h) (by simp [hy])]
      · exact Or.inr ⟨by simp, rfl⟩
      · rcases h15 with h | h <;>
          [exact absurd (ihφT.mpr h) (by simp [hx]);
           exact absurd (ihφF.mpr h) (by simp [hx])]
      · rcases h15 with h | h <;>
          [exact absurd (ihφT.mpr h) (by simp [hx]);
           exact absurd (ihφF.mpr h) (by simp [hx])]
      · rcases h15 with h | h <;>
          [exact absurd (ihφT.mpr h) (by simp [hx]);
           exact absurd (ihφF.mpr h) (by simp [hx])]
      · exact Or.inl ⟨rfl, by simp⟩
      · rcases h16 with h | h <;>
          [exact absurd (ihψT.mpr h) (by simp [hy]);
           exact absurd (ihψF.mpr h) (by simp [hy])]
      · exact Or.inl ⟨rfl, by simp⟩
  · rw [realize_orTerm_wk, WeakKleeneVal.or_eq_f_iff, ihφF, ihψF]
    constructor
    · rintro ⟨hnφ, hnψ⟩
      simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
        hc21 (rBkRule12 p q) (hmem _ (by simp)) rfl rfl σ
          (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnφ)
          (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnψ)
          (by simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using hnot_S hφS₀)
    · intro hnorT
      have hnor' : (notTerm (orTerm (Term.var p) (Term.var q))).subst σ ∈ T := by
        simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using hnorT
      have h13 := hc11 (rBkRule13 p q) (hmem _ (by simp)) rfl rfl σ
        hnor' (by simpa only [subst_notTerm, subst_var_eq, hσp] using hnot_S hφsub)
      have h14 := hc11 (rBkRule14 p q) (hmem _ (by simp)) rfl rfl σ
        hnor' (by simpa only [subst_notTerm, subst_var_eq, hσq] using hnot_S hψsub)
      simp only [subst_notTerm, subst_var_eq, hσp, hσq] at h13 h14
      exact ⟨h13, h14⟩

/-- `{p, ¬p}`-analytic completeness of `rBk p q` for `bkMat.setSetRel P`. -/
theorem rBk_provableIn_theta_of_bkMat {p q : P} (hpq : p ≠ q)
    {Γ Δ : Set (sigInfec.Term P)} (hM : bkMat.setSetRel P Γ Δ) :
    SetSetProvableIn (rBk p q) (Term.sepSubtermClosure thetaPwkBk (Γ ∪ Δ)) Γ Δ := by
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
    exists_partition_of_not_setSetProvableIn (rBk_isFinitary p q) hΓS hΔS hnot
  have hnot_mem : ∀ {φ : sigInfec.Term P}, φ ∈ T → φ ∈ F → False := fun hT hF ↦
    Set.notMem_empty _ (hdisj ▸ Set.mem_inter hT hF)
  have hc20 : ∀ (r : SetSetRule sigInfec P) {a₁ a₂ : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a₁, a₂} → r.conclusions = ∅ →
      ∀ (σ : P → sigInfec.Term P), a₁.subst σ ∈ T → a₂.subst σ ∈ T → False := by
    intro r a₁ a₂ hr hp hc σ ha₁ ha₂
    rcases hclosed r hr σ (fun γ hγ ↦ by
        rw [hp, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
        rcases hγ with rfl | rfl <;> assumption)
      (fun δ hδ ↦ False.elim (by rw [hc] at hδ; exact Set.notMem_empty _ hδ)) with ⟨δ, hδ, _⟩
    rw [hc] at hδ
    exact Set.notMem_empty _ hδ
  have hc11 : ∀ (r : SetSetRule sigInfec P) {a b : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a} → r.conclusions = {b} →
      ∀ (σ : P → sigInfec.Term P), a.subst σ ∈ T → b.subst σ ∈ S → b.subst σ ∈ T := by
    intro r a b hr hp hc σ ha hbS
    rcases hclosed r hr σ (fun γ hγ ↦ by rw [hp, Set.mem_singleton_iff] at hγ; exact hγ ▸ ha)
      (fun δ hδ ↦ by rw [hc, Set.mem_singleton_iff] at hδ; exact hδ ▸ hbS) with ⟨δ, hδ, hδT⟩
    rw [hc, Set.mem_singleton_iff] at hδ
    exact hδ ▸ hδT
  have hc21 : ∀ (r : SetSetRule sigInfec P) {a₁ a₂ b : sigInfec.Term P},
      r ∈ (rBk p q).schemas → r.premises = {a₁, a₂} → r.conclusions = {b} →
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
      r ∈ (rBk p q).schemas → r.premises = {a} → r.conclusions = {b₁, b₂} →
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
  have hcontra : ∀ {χ : sigInfec.Term P}, χ ∈ T → notTerm χ ∈ T → False := fun {χ} h1 h2 ↦
    hc20 (rBkRule1 p) (by rw [rBk_schemas_def]; exact Set.mem_insert _ _) rfl rfl (fun _ ↦ χ)
      (by simpa only [subst_var_eq] using h1) (by simpa only [subst_notTerm, subst_var_eq] using h2)
  let v : P → WeakKleeneVal := fun x ↦
    if Term.var x ∈ T then .t else if notTerm (Term.var x) ∈ T then .f else .u
  have hv_iff : ∀ φ : sigInfec.Term P, φ ∈ S₀ →
      (φ.realize v = .t ↔ φ ∈ T) ∧ (φ.realize v = .f ↔ notTerm φ ∈ T) := by
    intro φ
    induction φ using sigInfec_term_ind with
    | var x =>
      intro _
      rw [Term.realize_var]
      dsimp only [v]
      split_ifs with hx hnx
      · exact ⟨⟨fun _ ↦ hx, fun _ ↦ rfl⟩,
          ⟨(fun h ↦ by cases h), fun h ↦ False.elim (hcontra hx h)⟩⟩
      · exact ⟨⟨(fun h ↦ by cases h), fun h ↦ False.elim (hx h)⟩,
          ⟨fun _ ↦ hnx, fun _ ↦ rfl⟩⟩
      · exact ⟨⟨(fun h ↦ by cases h), fun h ↦ False.elim (hx h)⟩,
          ⟨(fun h ↦ by cases h), fun h ↦ False.elim (hnx h)⟩⟩
    | not φ ih =>
      intro hφS₀
      have hφsub : φ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_notTerm_iff.mpr (Or.inr (Term.isSubterm_refl _))) hφS₀
      obtain ⟨ihT, ihF⟩ := ih hφsub
      exact bk_not_case hS₀_S hnot_S hc11 hφS₀ hφsub ihT ihF
    | and φ ψ ihφ ihψ =>
      intro hφS₀
      have hφsub : φ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_andTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _)))) hφS₀
      have hψsub : ψ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_andTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _)))) hφS₀
      obtain ⟨ihφT, ihφF⟩ := ihφ hφsub
      obtain ⟨ihψT, ihψF⟩ := ihψ hψsub
      exact bk_and_case hpq hS₀_S hnot_S hc11 hc21 hc12 hcontra hφS₀ hφsub hψsub
        ihφT ihφF ihψT ihψF
    | or φ ψ ihφ ihψ =>
      intro hφS₀
      have hφsub : φ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_orTerm_iff.mpr (Or.inr (Or.inl (Term.isSubterm_refl _)))) hφS₀
      have hψsub : ψ ∈ S₀ := Term.isSubterm_mem_setSubtermClosure
        (isSubterm_orTerm_iff.mpr (Or.inr (Or.inr (Term.isSubterm_refl _)))) hφS₀
      obtain ⟨ihφT, ihφF⟩ := ihφ hφsub
      obtain ⟨ihψT, ihψF⟩ := ihψ hψsub
      exact bk_or_case hpq hS₀_S hnot_S hc11 hc21 hc12 hcontra hφS₀ hφsub hψsub
        ihφT ihφF ihψT ihψF
  rw [LogicalMatrix.setSetRel_iff] at hM
  obtain ⟨δ, hδΔ, hδD⟩ := hM v fun γ hγ ↦
    (mem_bkMat_designated_iff _).mpr
      ((hv_iff γ (Term.subset_setSubtermClosure _ (Or.inl hγ))).1.mpr (hΓT hγ))
  have hδT : δ ∈ T := (hv_iff δ (Term.subset_setSubtermClosure _ (Or.inr hδΔ))).1.mp
    ((mem_bkMat_designated_iff _).mp hδD)
  exact hnot_mem hδT (hΔF hδΔ)

/-- **Analyticity and Completeness of $\mathsf{R}_{\mathbf{BK}}$** (`bk.tex`):
`rBk p q` is $\Theta$-analytic for $\Theta = \{p, \neg p\}$ and axiomatizes `bkMat.setSetRel P`.
-/
theorem rBk_isThetaAnalytic_and_complete {p q : P} (hpq : p ≠ q) :
    (rBk p q).IsThetaAnalytic thetaPwkBk ∧ SetSetProvable (rBk p q) = bkMat.setSetRel P := by
  have hcomp : SetSetProvable (rBk p q) = bkMat.setSetRel P := by
    ext Γ Δ
    constructor
    · exact SetSetCalculus.sound (rBk_soundForMatrix p q)
    · intro hM
      obtain ⟨d⟩ := rBk_provableIn_theta_of_bkMat hpq hM
      exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩
  refine ⟨?_, hcomp⟩
  intro Γ Δ hprov
  have hM : bkMat.setSetRel P Γ Δ := hcomp ▸ hprov
  exact rBk_provableIn_theta_of_bkMat hpq hM

/-- $\Theta$-analyticity of `rBk p q` for $\Theta = \{p, \neg p\}$. -/
theorem rBk_isThetaAnalytic {p q : P} (hpq : p ≠ q) :
    (rBk p q).IsThetaAnalytic thetaPwkBk :=
  (rBk_isThetaAnalytic_and_complete hpq).1

/-- Completeness equation `SetSetProvable (rBk p q) = bkMat.setSetRel P`. -/
theorem rBk_setSetProvable_eq_bkMat {p q : P} (hpq : p ≠ q) :
    SetSetProvable (rBk p q) = bkMat.setSetRel P :=
  (rBk_isThetaAnalytic_and_complete hpq).2

end BkSetSet

/-! ### Dualization Remark (`bk.tex`, Remark on Dualization) -/

section Dualization

/-- Formula dualization swapping $\land$ and $\lor$ while preserving variables and $\neg$. -/
def dualTerm {P : Type*} : sigInfec.Term P → sigInfec.Term P :=
  sigInfecTermRec (fun p ↦ Term.var p) (fun _ d ↦ notTerm d)
    (fun _ _ d₁ d₂ ↦ orTerm d₁ d₂) (fun _ _ d₁ d₂ ↦ andTerm d₁ d₂)

@[simp]
theorem dualTerm_var {P : Type*} (p : P) : dualTerm (Term.var p) = Term.var p := rfl

@[simp]
theorem dualTerm_notTerm {P : Type*} (φ : sigInfec.Term P) :
    dualTerm (notTerm φ) = notTerm (dualTerm φ) := rfl

@[simp]
theorem dualTerm_andTerm {P : Type*} (φ ψ : sigInfec.Term P) :
    dualTerm (andTerm φ ψ) = orTerm (dualTerm φ) (dualTerm ψ) := rfl

@[simp]
theorem dualTerm_orTerm {P : Type*} (φ ψ : sigInfec.Term P) :
    dualTerm (orTerm φ ψ) = andTerm (dualTerm φ) (dualTerm ψ) := rfl

/-- Formula dualization is an involution. -/
@[simp]
theorem dualTerm_dualTerm {P : Type*} (φ : sigInfec.Term P) :
    dualTerm (dualTerm φ) = φ := by
  induction φ using sigInfec_term_ind with
  | var _ => rfl
  | not _ ih => simp only [dualTerm_notTerm, ih]
  | and _ _ ih₁ ih₂ => simp only [dualTerm_andTerm, dualTerm_orTerm, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [dualTerm_orTerm, dualTerm_andTerm, ih₁, ih₂]

/-- Truth-value swap $\mathbf{f} \leftrightarrow \mathbf{t}$ fixing $\mathbf{u}$. -/
def flipFT : WeakKleeneVal → WeakKleeneVal
  | .f => .t
  | .u => .u
  | .t => .f

@[simp]
theorem flipFT_f : flipFT .f = .t := rfl

@[simp]
theorem flipFT_u : flipFT .u = .u := rfl

@[simp]
theorem flipFT_t : flipFT .t = .f := rfl

@[simp]
theorem flipFT_flipFT (x : WeakKleeneVal) : flipFT (flipFT x) = x := by
  cases x <;> rfl

/-- Truth-value carrier of the dual Weak Kleene algebra $\mathbf{B}_{\mathbf{u}}'$. -/
@[ext]
structure DualWeakKleeneVal : Type where
  /-- Underlying element of $B_{\mathbf{u}}$. -/
  val : WeakKleeneVal
  deriving DecidableEq

instance : Nonempty DualWeakKleeneVal := ⟨⟨.u⟩⟩

/-- Dual Weak Kleene algebra $\mathbf{B}_{\mathbf{u}}'$ swapping $\land$ and $\lor$. -/
instance : sigInfec.Structure DualWeakKleeneVal where
  funMap := fun {n} f x ↦ match n, f with
    | 2, InfecBinOp.land => ⟨WeakKleeneVal.or (x 0).val (x 1).val⟩
    | 2, InfecBinOp.lor => ⟨WeakKleeneVal.and (x 0).val (x 1).val⟩
    | 1, InfecUnOp.neg => ⟨WeakKleeneVal.not (x 0).val⟩
    | 0, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

@[simp]
theorem realize_andTerm_dual {P : Type*} (φ ψ : sigInfec.Term P) (v : P → DualWeakKleeneVal) :
    (andTerm φ ψ).realize v = ⟨WeakKleeneVal.or (φ.realize v).val (ψ.realize v).val⟩ := rfl

@[simp]
theorem realize_orTerm_dual {P : Type*} (φ ψ : sigInfec.Term P) (v : P → DualWeakKleeneVal) :
    (orTerm φ ψ).realize v = ⟨WeakKleeneVal.and (φ.realize v).val (ψ.realize v).val⟩ := rfl

@[simp]
theorem realize_notTerm_dual {P : Type*} (φ : sigInfec.Term P) (v : P → DualWeakKleeneVal) :
    (notTerm φ).realize v = ⟨WeakKleeneVal.not (φ.realize v).val⟩ := rfl

/-- The dual matrix $\mathbb{M}' = \langle \mathbf{B}_{\mathbf{u}}', \{\mathbf{f}\} \rangle$
(`bk.tex`, Remark on Dualization). -/
def dualMat : LogicalMatrix sigInfec DualWeakKleeneVal where
  designated := {⟨.f⟩}

@[simp]
theorem mem_dualMat_designated_iff (x : DualWeakKleeneVal) :
    x ∈ dualMat.designated ↔ x.val = .f := by
  simp only [dualMat, Set.mem_singleton_iff, DualWeakKleeneVal.ext_iff]

private lemma flipFT_realize_eq_dual {P : Type*} (φ : sigInfec.Term P) (v : P → WeakKleeneVal) :
    flipFT (φ.realize v) = (φ.realize fun p ↦ DualWeakKleeneVal.mk (flipFT (v p))).val := by
  induction φ using sigInfec_term_ind with
  | var p => rfl
  | not φ ih =>
    simp only [realize_notTerm_wk, realize_notTerm_dual, ← ih]
    cases φ.realize v <;> rfl
  | and φ ψ ih₁ ih₂ =>
    simp only [realize_andTerm_wk, realize_andTerm_dual, ← ih₁, ← ih₂]
    cases φ.realize v <;> cases ψ.realize v <;> rfl
  | or φ ψ ih₁ ih₂ =>
    simp only [realize_orTerm_wk, realize_orTerm_dual, ← ih₁, ← ih₂]
    cases φ.realize v <;> cases ψ.realize v <;> rfl

private lemma dualTerm_realize_wk {P : Type*} (φ : sigInfec.Term P) (v : P → WeakKleeneVal) :
    (dualTerm φ).realize v = (φ.realize fun p ↦ DualWeakKleeneVal.mk (v p)).val := by
  induction φ using sigInfec_term_ind with
  | var _ => rfl
  | not _ ih => simp only [dualTerm_notTerm, realize_notTerm_wk, realize_notTerm_dual, ih]
  | and _ _ ih₁ ih₂ =>
    simp only [dualTerm_andTerm, realize_orTerm_wk, realize_andTerm_dual, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    simp only [dualTerm_orTerm, realize_andTerm_wk, realize_orTerm_dual, ih₁, ih₂]

/-- Truth-value renaming isomorphism between $\mathbb{M}_{\mathbf{BK}}$ and $\mathbb{M}'$. -/
theorem bkMat_setSetRel_iff_dualMat {P : Type*} (Γ Δ : Set (sigInfec.Term P)) :
    bkMat.setSetRel P Γ Δ ↔ dualMat.setSetRel P Γ Δ := by
  simp only [LogicalMatrix.setSetRel_iff, mem_bkMat_designated_iff, mem_dualMat_designated_iff]
  constructor
  · intro h v hv
    obtain ⟨δ, hδΔ, hδD⟩ := h (fun p ↦ flipFT (v p).val) fun γ hγ ↦ by
      have heq := flipFT_realize_eq_dual γ fun p ↦ flipFT (v p).val
      have hsimp : (fun p ↦ DualWeakKleeneVal.mk (flipFT (flipFT (v p).val))) = v :=
        funext fun p ↦ DualWeakKleeneVal.ext (flipFT_flipFT _)
      rw [hsimp] at heq
      have hvf := hv γ hγ
      rw [← heq] at hvf
      cases hr : γ.realize fun p ↦ flipFT (v p).val <;> simp_all
    refine ⟨δ, hδΔ, ?_⟩
    have heq := flipFT_realize_eq_dual δ fun p ↦ flipFT (v p).val
    have hsimp : (fun p ↦ DualWeakKleeneVal.mk (flipFT (flipFT (v p).val))) = v :=
      funext fun p ↦ DualWeakKleeneVal.ext (flipFT_flipFT _)
    rw [hsimp] at heq
    rw [← heq, hδD, flipFT_t]
  · intro h v hv
    obtain ⟨δ, hδΔ, hδD⟩ := h (fun p ↦ DualWeakKleeneVal.mk (flipFT (v p))) fun γ hγ ↦ by
      rw [← flipFT_realize_eq_dual γ v, hv γ hγ, flipFT_t]
    refine ⟨δ, hδΔ, ?_⟩
    rw [← flipFT_realize_eq_dual δ v] at hδD
    cases hr : δ.realize v <;> simp_all

/-- Dualization relating $\mathbb{M}'$ and $\mathbb{M}_{\mathbf{PWK}}$ via swapping antecedent and
succedent together with `dualTerm` (`bk.tex`, Remark on Dualization). -/
theorem dualMat_setSetRel_iff_pwkMat_dual {P : Type*} (Γ Δ : Set (sigInfec.Term P)) :
    dualMat.setSetRel P Γ Δ ↔ pwkMat.setSetRel P (dualTerm '' Δ) (dualTerm '' Γ) := by
  simp only [LogicalMatrix.setSetRel_iff, mem_dualMat_designated_iff, mem_pwkMat_designated_iff]
  constructor
  · intro h v hv
    by_contra hnot
    push Not at hnot
    obtain ⟨δ, hδΔ, hδf⟩ := h (fun p ↦ DualWeakKleeneVal.mk (v p)) fun γ hγ ↦ by
      have hnf := hnot (dualTerm γ) ⟨γ, hγ, rfl⟩
      rw [dualTerm_realize_wk] at hnf
      cases hval : (γ.realize fun p ↦ DualWeakKleeneVal.mk (v p)).val <;> simp_all
    have hδD := hv (dualTerm δ) ⟨δ, hδΔ, rfl⟩
    rw [dualTerm_realize_wk, hδf] at hδD
    rcases hδD with h1 | h2
    · cases h1
    · cases h2
  · intro h v hv
    by_contra hnot
    push Not at hnot
    obtain ⟨χ, ⟨γ, hγΓ, rfl⟩, hχD⟩ := h (fun p ↦ (v p).val) fun φ ⟨δ, hδΔ, hφ⟩ ↦ by
      subst hφ
      have hv_eq : (fun p ↦ DualWeakKleeneVal.mk (v p).val) = v := rfl
      rw [dualTerm_realize_wk, hv_eq]
      cases hval : (δ.realize v).val
      · exact False.elim (hnot δ hδΔ hval)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hv_eq : (fun p ↦ DualWeakKleeneVal.mk (v p).val) = v := rfl
    rw [dualTerm_realize_wk, hv_eq, hv γ hγΓ] at hχD
    rcases hχD with h1 | h2
    · cases h1
    · cases h2

/-- Combined matrix duality between $\mathbb{M}_{\mathbf{BK}}$ and $\mathbb{M}_{\mathbf{PWK}}$:
$\Phi \rhd_{\mathbf{BK}} \Psi$ iff $\Psi^{\mathrm{d}} \rhd_{\mathbf{PWK}} \Phi^{\mathrm{d}}$. -/
theorem bkMat_setSetRel_iff_pwkMat_dual {P : Type*} (Γ Δ : Set (sigInfec.Term P)) :
    bkMat.setSetRel P Γ Δ ↔ pwkMat.setSetRel P (dualTerm '' Δ) (dualTerm '' Γ) :=
  (bkMat_setSetRel_iff_dualMat Γ Δ).trans (dualMat_setSetRel_iff_pwkMat_dual Γ Δ)

/-- Rule dualization turning antecedent/succedent upside down and swapping $\land$ with $\lor$. -/
def dualizeSetSetRule {P : Type*} (r : SetSetRule sigInfec P) : SetSetRule sigInfec P where
  premises := dualTerm '' r.conclusions
  conclusions := dualTerm '' r.premises

/-- Definitional expansion of `dualizeSetSetRule`. -/
theorem dualizeSetSetRule_def {P : Type*} (r : SetSetRule sigInfec P) :
    dualizeSetSetRule r = ⟨dualTerm '' r.conclusions, dualTerm '' r.premises⟩ := rfl

@[simp, grind =]
theorem dualizeSetSetRule_premises {P : Type*} (r : SetSetRule sigInfec P) :
    (dualizeSetSetRule r).premises = dualTerm '' r.conclusions := rfl

@[simp, grind =]
theorem dualizeSetSetRule_conclusions {P : Type*} (r : SetSetRule sigInfec P) :
    (dualizeSetSetRule r).conclusions = dualTerm '' r.premises := rfl

/-- Calculus dualization applying `dualizeSetSetRule` to every rule schema. -/
def dualizeSetSetCalculus {P : Type*} (R : SetSetCalculus sigInfec P) :
    SetSetCalculus sigInfec P where
  schemas := dualizeSetSetRule '' R.schemas

/-- Definitional expansion of `dualizeSetSetCalculus`. -/
theorem dualizeSetSetCalculus_def {P : Type*} (R : SetSetCalculus sigInfec P) :
    dualizeSetSetCalculus R = ⟨dualizeSetSetRule '' R.schemas⟩ := rfl

@[simp, grind =]
theorem dualizeSetSetCalculus_schemas {P : Type*} (R : SetSetCalculus sigInfec P) :
    (dualizeSetSetCalculus R).schemas = dualizeSetSetRule '' R.schemas := rfl

private lemma dualize_pair {P : Type*} (a b : sigInfec.Term P) :
    dualTerm '' ({a, b} : Set (sigInfec.Term P)) = {dualTerm a, dualTerm b} := by
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma dualize_singleton {P : Type*} (a : sigInfec.Term P) :
    dualTerm '' ({a} : Set (sigInfec.Term P)) = {dualTerm a} :=
  Set.image_singleton

/-- Syntactic dualization identity (`bk.tex`, Remark on Dualization):
the dualization of $\mathsf{R}_{\mathbf{PWK}}$ is literally $\mathsf{R}_{\mathbf{BK}}$. -/
theorem rPwk_dualize_eq_rBk {P : Type*} (p q : P) :
    dualizeSetSetCalculus (rPwk p q) = rBk p q := by
  ext r
  rw [dualizeSetSetCalculus_schemas, rBk_schemas_def]
  simp only [Set.mem_image, rPwk_schemas_def]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [dualizeSetSetRule_def]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rPwkRule1_eq, rPwkRule2_eq, rPwkRule3_eq, rPwkRule4_eq, rPwkRule5_eq, rPwkRule6_eq,
      rPwkRule7_eq, rPwkRule8_eq, rPwkRule9_eq, rPwkRule10_eq, rPwkRule11_eq, rPwkRule12_eq,
      rPwkRule13_eq, rPwkRule14_eq, rPwkRule15_eq, rPwkRule16_eq, rPwkRule17_eq, rPwkRule18_eq,
      rPwkRule19_eq, rPwkRule20_eq, Set.image_empty, dualize_pair, dualize_singleton,
      dualTerm_var, dualTerm_notTerm, dualTerm_andTerm, dualTerm_orTerm] <;>
    simp only [← rBkRule1_eq p, ← rBkRule2_eq p, ← rBkRule3_eq p, ← rBkRule4_eq p q,
      ← rBkRule5_eq p q, ← rBkRule6_eq p q, ← rBkRule7_eq p q, ← rBkRule10_eq p q,
      ← rBkRule11_eq p q, ← rBkRule12_eq p q, ← rBkRule13_eq p q, ← rBkRule14_eq p q,
      ← rBkRule15_eq p q, ← rBkRule16_eq p q, ← rBkRule17_eq p q, ← rBkRule18_eq p q,
      ← rBkRule19_eq p q, ← rBkRule20_eq p q, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true]
    · rw [Set.pair_comm (Term.var p) (notTerm (Term.var p)), ← rBkRule8_eq p q]
      simp only [true_or, or_true]
    · rw [Set.pair_comm (Term.var q) (notTerm (Term.var q)), ← rBkRule9_eq p q]
      simp only [true_or, or_true]
  · intro hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨rPwkRule1 p, Or.inl rfl, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule1_eq, Set.image_empty, dualize_pair,
        dualTerm_var, dualTerm_notTerm, rBkRule1_eq]
    · refine ⟨rPwkRule3 p, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule3_eq, dualize_singleton, dualTerm_var,
        dualTerm_notTerm, rBkRule2_eq]
    · refine ⟨rPwkRule2 p, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule2_eq, dualize_singleton, dualTerm_notTerm,
        dualTerm_var, rBkRule3_eq]
    · refine ⟨rPwkRule15 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule15_eq, dualize_pair, dualize_singleton,
        dualTerm_var, dualTerm_orTerm, rBkRule4_eq]
    · refine ⟨rPwkRule18 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule18_eq, dualize_pair, dualize_singleton,
        dualTerm_notTerm, dualTerm_var, dualTerm_orTerm, rBkRule5_eq]
    · refine ⟨rPwkRule17 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule17_eq, dualize_pair, dualize_singleton,
        dualTerm_notTerm, dualTerm_var, dualTerm_orTerm, rBkRule6_eq]
    · refine ⟨rPwkRule16 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule16_eq, dualize_pair, dualize_singleton,
        dualTerm_var, dualTerm_notTerm, dualTerm_orTerm, rBkRule7_eq]
    · refine ⟨rPwkRule19 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule19_eq, dualize_singleton, dualize_pair,
        dualTerm_notTerm, dualTerm_orTerm, dualTerm_var,
        Set.pair_comm (Term.var p) (notTerm (Term.var p)), rBkRule8_eq]
    · refine ⟨rPwkRule20 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule20_eq, dualize_singleton, dualize_pair,
        dualTerm_notTerm, dualTerm_orTerm, dualTerm_var,
        Set.pair_comm (Term.var q) (notTerm (Term.var q)), rBkRule9_eq]
    · refine ⟨rPwkRule13 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule13_eq, dualize_singleton, dualTerm_orTerm,
        dualTerm_var, rBkRule10_eq]
    · refine ⟨rPwkRule14 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule14_eq, dualize_singleton, dualTerm_orTerm,
        dualTerm_var, rBkRule11_eq]
    · refine ⟨rPwkRule8 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule8_eq, dualize_pair, dualize_singleton,
        dualTerm_notTerm, dualTerm_var, dualTerm_andTerm, rBkRule12_eq]
    · refine ⟨rPwkRule10 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule10_eq, dualize_singleton, dualTerm_notTerm,
        dualTerm_andTerm, dualTerm_var, rBkRule13_eq]
    · refine ⟨rPwkRule12 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule12_eq, dualize_singleton, dualTerm_notTerm,
        dualTerm_andTerm, dualTerm_var, rBkRule14_eq]
    · refine ⟨rPwkRule9 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule9_eq, dualize_singleton, dualize_pair,
        dualTerm_andTerm, dualTerm_var, dualTerm_notTerm,
        Set.pair_comm (Term.var p) (notTerm (Term.var p)), rBkRule15_eq]
    · refine ⟨rPwkRule11 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule11_eq, dualize_singleton, dualize_pair,
        dualTerm_andTerm, dualTerm_var, dualTerm_notTerm,
        Set.pair_comm (Term.var q) (notTerm (Term.var q)), rBkRule16_eq]
    · refine ⟨rPwkRule7 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule7_eq, dualize_pair, dualize_singleton,
        dualTerm_notTerm, dualTerm_var, dualTerm_andTerm, rBkRule17_eq]
    · refine ⟨rPwkRule6 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule6_eq, dualize_pair, dualize_singleton,
        dualTerm_var, dualTerm_notTerm, dualTerm_andTerm, rBkRule18_eq]
    · refine ⟨rPwkRule5 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule5_eq, dualize_pair, dualize_singleton,
        dualTerm_var, dualTerm_andTerm, rBkRule19_eq]
    · refine ⟨rPwkRule4 p q, by simp, ?_⟩
      simp only [dualizeSetSetRule_def, rPwkRule4_eq, dualize_singleton, dualize_pair,
        dualTerm_andTerm, dualTerm_var, rBkRule20_eq]

end Dualization

end WeakKleene
