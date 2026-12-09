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

/-!
# Lifting, Containment, Soundness, and Contextual Deduction for $\mathcal{H}_{\mathbf{BK}}$

Formalization of the lifted-rule machinery and first half of the $\textsc{Set-Fmla}$ Hilbert
calculus development in Section 5 (`bk.tex`) of Vitor Greati, Sérgio Marcelino, and Umberto
Rivieccio, *Finite Hilbert systems for Weak Kleene logics* (`arXiv:2401.03265`):

1. **Lifted rule transformations and containment condition** (`def:lifted`,
   `def:containment_condition`): `orLiftRule`, `impLiftRule`, and
   `SatisfiesContainmentCondition`.
2. **Calculus $\mathcal{H}_{\mathbf{BK}}$** (`def:bksetfmla`): the 47-schema finite
   $\textsc{Set-Fmla}$ calculus `hBk`, finitariness (`hBk_isFinitary`, `hBk_finite_schemas`),
   containment characterization (`hBk_schemas_eq_containmentFilter`), and matrix soundness
   (`hBk_soundForMatrix`, `lem:soundness`).
3. **Derived rules $\mathbf{BK}_{25}$–$\mathbf{BK}_{28}$, lifting, and $\mathbf{BK}_{1\star}$-free
   contextual deduction**:
   `hBk_derive_rule25`–`hBk_derive_rule28` (`prop:basic_deriv_rules_bk`),
   `hBk_orLift_erase_oneStar` (`lem:liftedderivableor`),
   `hBk_impLift_erase_oneStar` (`coro:liftderivableimp`),
   `hBk_lift_derivable_without_oneStar` (`coro:lift_derivable_rules`), and
   `hBk_dedthe_without_oneStar` / `hBk_dedthe_seq_without_oneStar` (`prop:dedtheclassphi`).

## Main declarations

- `WeakKleene.orLiftRule`, `WeakKleene.impLiftRule`, `WeakKleene.SatisfiesContainmentCondition`.
- `WeakKleene.hBkRule1Star`, `WeakKleene.hBkRule2`, ..., `WeakKleene.hBkRule24`,
  `WeakKleene.hBkNon1StarBase`, `WeakKleene.hBk`, `WeakKleene.hBk_schemas_def`,
  `WeakKleene.hBk_schemas_eq_containmentFilter`, `WeakKleene.hBk_isFinitary`,
  `WeakKleene.hBk_finite_schemas`, `WeakKleene.hBk_soundForMatrix`, `WeakKleene.hBk_sound`.
- `WeakKleene.hBk_derive_rule25`, `WeakKleene.hBk_derive_rule26`, `WeakKleene.hBk_derive_rule27`,
  `WeakKleene.hBk_derive_rule28`, `WeakKleene.hBk_orLift_formula_without_oneStar`,
  `WeakKleene.hBk_orLift_erase_oneStar`, `WeakKleene.hBk_impLift_erase_oneStar`,
  `WeakKleene.hBk_lift_derivable_without_oneStar`, `WeakKleene.hBk_dedthe_without_oneStar`,
  `WeakKleene.hBk_dedthe_seq_without_oneStar`.

## Source correspondence

- `bk.tex` (`arXiv:2401.03265`):
  - Definition `\label{def:lifted}` and Definition `\label{def:containment_condition}`.
  - Definition `\label{def:bksetfmla}` of $\mathcal{H}_{\mathbf{BK}}$.
  - Lemma `\label{lem:soundness}`.
  - Proposition `\label{prop:basic_deriv_rules_bk}` ($\mathbf{BK}_{25}$–$\mathbf{BK}_{28}$).
  - Lemma `\label{lem:liftedderivableor}`, Corollary `\label{coro:liftderivableimp}`, and
    Corollary `\label{coro:lift_derivable_rules}`.
  - Proposition `\label{prop:dedtheclassphi}`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

/-! ### Lifted Rule Transformations and Calculus $\mathcal{H}_{\mathbf{BK}}$ -/

section BkSetFmlaDefs

variable {P : Type*}

/-- The $\lor$-lifted rule $\mathsf{r}^\lor$ prepending `Term.var s ∨ ·` to every premise and
conclusion of `ru` (`bk.tex`, `def:lifted` item 1). -/
def orLiftRule (s : P) (ru : SetFmlaRule sigInfec P) : SetFmlaRule sigInfec P where
  premises := (fun γ ↦ orTerm (Term.var s) γ) '' ru.premises
  conclusion := orTerm (Term.var s) ru.conclusion

/-- The $\to$-lifted rule $\mathsf{r}^\to$ prepending `Term.var s → ·` to every premise and
conclusion of `ru` (`bk.tex`, `def:lifted` item 2). -/
def impLiftRule (s : P) (ru : SetFmlaRule sigInfec P) : SetFmlaRule sigInfec P where
  premises := (fun γ ↦ impTerm (Term.var s) γ) '' ru.premises
  conclusion := impTerm (Term.var s) ru.conclusion

/-- Definitional expansion of `orLiftRule`. -/
theorem orLiftRule_def (s : P) (ru : SetFmlaRule sigInfec P) :
    orLiftRule s ru =
      ⟨(fun γ ↦ orTerm (Term.var s) γ) '' ru.premises,
        orTerm (Term.var s) ru.conclusion⟩ := rfl

/-- Premises of `orLiftRule s ru`. -/
@[simp, grind =]
theorem orLiftRule_premises (s : P) (ru : SetFmlaRule sigInfec P) :
    (orLiftRule s ru).premises = (fun γ ↦ orTerm (Term.var s) γ) '' ru.premises := rfl

/-- Conclusion of `orLiftRule s ru`. -/
@[simp, grind =]
theorem orLiftRule_conclusion (s : P) (ru : SetFmlaRule sigInfec P) :
    (orLiftRule s ru).conclusion = orTerm (Term.var s) ru.conclusion := rfl

/-- Definitional expansion of `impLiftRule`. -/
theorem impLiftRule_def (s : P) (ru : SetFmlaRule sigInfec P) :
    impLiftRule s ru =
      ⟨(fun γ ↦ impTerm (Term.var s) γ) '' ru.premises,
        impTerm (Term.var s) ru.conclusion⟩ := rfl

/-- Premises of `impLiftRule s ru`. -/
@[simp, grind =]
theorem impLiftRule_premises (s : P) (ru : SetFmlaRule sigInfec P) :
    (impLiftRule s ru).premises = (fun γ ↦ impTerm (Term.var s) γ) '' ru.premises := rfl

/-- Conclusion of `impLiftRule s ru`. -/
@[simp, grind =]
theorem impLiftRule_conclusion (s : P) (ru : SetFmlaRule sigInfec P) :
    (impLiftRule s ru).conclusion = impTerm (Term.var s) ru.conclusion := rfl

/-- The containment condition for a $\textsc{Set-Fmla}$ rule schema
(`bk.tex`, `def:containment_condition`): $\mathsf{props}(\delta) \subseteq \mathsf{props}[\Gamma]$.
-/
def SatisfiesContainmentCondition {L : Language} {P : Type*}
    (ru : SetFmlaRule L P) : Prop :=
  ru.conclusion.vars ⊆ ⋃ γ ∈ ru.premises, γ.vars

/-- Definitional characterization of `SatisfiesContainmentCondition`. -/
@[simp, grind =]
theorem satisfiesContainmentCondition_iff {L : Language} {P : Type*}
    (ru : SetFmlaRule L P) :
    SatisfiesContainmentCondition ru ↔ ru.conclusion.vars ⊆ ⋃ γ ∈ ru.premises, γ.vars := Iff.rfl

/-- Rule $\mathbf{BK}_{1\star}$: $\{p, \neg p\} / q$. -/
def hBkRule1Star (p q : P) : SetFmlaRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var p)}
  conclusion := Term.var q

/-- Rule $\mathbf{BK}_2$: $\{p\} / \neg\neg p$. -/
def hBkRule2 (p : P) : SetFmlaRule sigInfec P where
  premises := {Term.var p}
  conclusion := notTerm (notTerm (Term.var p))

/-- Rule $\mathbf{BK}_3$: $\{\neg\neg p\} / p$. -/
def hBkRule3 (p : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (notTerm (Term.var p))}
  conclusion := Term.var p

/-- Rule $\mathbf{BK}_4$: $\{p, q\} / p \land q$. -/
def hBkRule4 (p q : P) : SetFmlaRule sigInfec P where
  premises := {Term.var p, Term.var q}
  conclusion := andTerm (Term.var p) (Term.var q)

/-- Rule $\mathbf{BK}_5$: $\{\neg p, \neg q\} / \neg(p \land q)$. -/
def hBkRule5 (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (Term.var p), notTerm (Term.var q)}
  conclusion := notTerm (andTerm (Term.var p) (Term.var q))

/-- Rule $\mathbf{BK}_6$: $\{\neg p, q\} / \neg(p \land q)$. -/
def hBkRule6 (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (Term.var p), Term.var q}
  conclusion := notTerm (andTerm (Term.var p) (Term.var q))

/-- Rule $\mathbf{BK}_7$: $\{p, \neg q\} / \neg(p \land q)$. -/
def hBkRule7 (p q : P) : SetFmlaRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var q)}
  conclusion := notTerm (andTerm (Term.var p) (Term.var q))

/-- Rule $\mathbf{BK}_{8\star}$: $\{\neg(p \land q)\} / \neg p \lor p$. -/
def hBkRule8Star (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (andTerm (Term.var p) (Term.var q))}
  conclusion := orTerm (notTerm (Term.var p)) (Term.var p)

/-- Rule $\mathbf{BK}_{9\star}$: $\{\neg(p \land q)\} / \neg q \lor q$. -/
def hBkRule9Star (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (andTerm (Term.var p) (Term.var q))}
  conclusion := orTerm (notTerm (Term.var q)) (Term.var q)

/-- Rule $\mathbf{BK}_{10}$: $\{p \land q\} / p$. -/
def hBkRule10 (p q : P) : SetFmlaRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusion := Term.var p

/-- Rule $\mathbf{BK}_{11}$: $\{p \land q\} / q$. -/
def hBkRule11 (p q : P) : SetFmlaRule sigInfec P where
  premises := {andTerm (Term.var p) (Term.var q)}
  conclusion := Term.var q

/-- Rule $\mathbf{BK}_{12}$: $\{\neg p, \neg q\} / \neg(p \lor q)$. -/
def hBkRule12 (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (Term.var p), notTerm (Term.var q)}
  conclusion := notTerm (orTerm (Term.var p) (Term.var q))

/-- Rule $\mathbf{BK}_{13}$: $\{\neg(p \lor q)\} / \neg p$. -/
def hBkRule13 (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (orTerm (Term.var p) (Term.var q))}
  conclusion := notTerm (Term.var p)

/-- Rule $\mathbf{BK}_{14}$: $\{\neg(p \lor q)\} / \neg q$. -/
def hBkRule14 (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (orTerm (Term.var p) (Term.var q))}
  conclusion := notTerm (Term.var q)

/-- Rule $\mathbf{BK}_{15\star}$: $\{p \lor q\} / p \lor \neg p$. -/
def hBkRule15Star (p q : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusion := orTerm (Term.var p) (notTerm (Term.var p))

/-- Rule $\mathbf{BK}_{16\star}$: $\{p \lor q\} / q \lor \neg q$. -/
def hBkRule16Star (p q : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusion := orTerm (Term.var q) (notTerm (Term.var q))

/-- Rule $\mathbf{BK}_{17}$: $\{\neg p, q\} / p \lor q$. -/
def hBkRule17 (p q : P) : SetFmlaRule sigInfec P where
  premises := {notTerm (Term.var p), Term.var q}
  conclusion := orTerm (Term.var p) (Term.var q)

/-- Rule $\mathbf{BK}_{18}$: $\{p, \neg q\} / p \lor q$. -/
def hBkRule18 (p q : P) : SetFmlaRule sigInfec P where
  premises := {Term.var p, notTerm (Term.var q)}
  conclusion := orTerm (Term.var p) (Term.var q)

/-- Rule $\mathbf{BK}_{19}$: $\{p, q\} / p \lor q$. -/
def hBkRule19 (p q : P) : SetFmlaRule sigInfec P where
  premises := {Term.var p, Term.var q}
  conclusion := orTerm (Term.var p) (Term.var q)

/-- Rule $\mathbf{BK}_{20}$: $\{p \lor q, \neg p\} / q$. -/
def hBkRule20 (p q : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q), notTerm (Term.var p)}
  conclusion := Term.var q

/-- Rule $\mathbf{BK}_{21}$: $\{p \lor (q \lor r)\} / (p \lor q) \lor r$. -/
def hBkRule21 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (orTerm (Term.var q) (Term.var r))}
  conclusion := orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{BK}_{22}$: $\{p \lor p\} / p$. -/
def hBkRule22 (p : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var p)}
  conclusion := Term.var p

/-- Rule $\mathbf{BK}_{23}$: $\{p \lor q\} / q \lor p$. -/
def hBkRule23 (p q : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q)}
  conclusion := orTerm (Term.var q) (Term.var p)

/-- Rule $\mathbf{BK}_{24}$: $\{p \lor q, r\} / \neg p \lor r$. -/
def hBkRule24 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var q), Term.var r}
  conclusion := orTerm (notTerm (Term.var p)) (Term.var r)

@[simp]
theorem hBkRule1Star_eq (p q : P) :
    hBkRule1Star p q = ⟨{Term.var p, notTerm (Term.var p)}, Term.var q⟩ := rfl

@[simp]
theorem hBkRule2_eq (p : P) :
    hBkRule2 p = ⟨{Term.var p}, notTerm (notTerm (Term.var p))⟩ := rfl

@[simp]
theorem hBkRule3_eq (p : P) :
    hBkRule3 p = ⟨{notTerm (notTerm (Term.var p))}, Term.var p⟩ := rfl

@[simp]
theorem hBkRule4_eq (p q : P) :
    hBkRule4 p q = ⟨{Term.var p, Term.var q}, andTerm (Term.var p) (Term.var q)⟩ := rfl

@[simp]
theorem hBkRule5_eq (p q : P) :
    hBkRule5 p q =
      ⟨{notTerm (Term.var p), notTerm (Term.var q)},
        notTerm (andTerm (Term.var p) (Term.var q))⟩ := rfl

@[simp]
theorem hBkRule6_eq (p q : P) :
    hBkRule6 p q =
      ⟨{notTerm (Term.var p), Term.var q},
        notTerm (andTerm (Term.var p) (Term.var q))⟩ := rfl

@[simp]
theorem hBkRule7_eq (p q : P) :
    hBkRule7 p q =
      ⟨{Term.var p, notTerm (Term.var q)},
        notTerm (andTerm (Term.var p) (Term.var q))⟩ := rfl

@[simp]
theorem hBkRule8Star_eq (p q : P) :
    hBkRule8Star p q =
      ⟨{notTerm (andTerm (Term.var p) (Term.var q))},
        orTerm (notTerm (Term.var p)) (Term.var p)⟩ := rfl

@[simp]
theorem hBkRule9Star_eq (p q : P) :
    hBkRule9Star p q =
      ⟨{notTerm (andTerm (Term.var p) (Term.var q))},
        orTerm (notTerm (Term.var q)) (Term.var q)⟩ := rfl

@[simp]
theorem hBkRule10_eq (p q : P) :
    hBkRule10 p q = ⟨{andTerm (Term.var p) (Term.var q)}, Term.var p⟩ := rfl

@[simp]
theorem hBkRule11_eq (p q : P) :
    hBkRule11 p q = ⟨{andTerm (Term.var p) (Term.var q)}, Term.var q⟩ := rfl

@[simp]
theorem hBkRule12_eq (p q : P) :
    hBkRule12 p q =
      ⟨{notTerm (Term.var p), notTerm (Term.var q)},
        notTerm (orTerm (Term.var p) (Term.var q))⟩ := rfl

@[simp]
theorem hBkRule13_eq (p q : P) :
    hBkRule13 p q =
      ⟨{notTerm (orTerm (Term.var p) (Term.var q))}, notTerm (Term.var p)⟩ := rfl

@[simp]
theorem hBkRule14_eq (p q : P) :
    hBkRule14 p q =
      ⟨{notTerm (orTerm (Term.var p) (Term.var q))}, notTerm (Term.var q)⟩ := rfl

@[simp]
theorem hBkRule15Star_eq (p q : P) :
    hBkRule15Star p q =
      ⟨{orTerm (Term.var p) (Term.var q)}, orTerm (Term.var p) (notTerm (Term.var p))⟩ := rfl

@[simp]
theorem hBkRule16Star_eq (p q : P) :
    hBkRule16Star p q =
      ⟨{orTerm (Term.var p) (Term.var q)}, orTerm (Term.var q) (notTerm (Term.var q))⟩ := rfl

@[simp]
theorem hBkRule17_eq (p q : P) :
    hBkRule17 p q = ⟨{notTerm (Term.var p), Term.var q}, orTerm (Term.var p) (Term.var q)⟩ := rfl

@[simp]
theorem hBkRule18_eq (p q : P) :
    hBkRule18 p q = ⟨{Term.var p, notTerm (Term.var q)}, orTerm (Term.var p) (Term.var q)⟩ := rfl

@[simp]
theorem hBkRule19_eq (p q : P) :
    hBkRule19 p q = ⟨{Term.var p, Term.var q}, orTerm (Term.var p) (Term.var q)⟩ := rfl

@[simp]
theorem hBkRule20_eq (p q : P) :
    hBkRule20 p q =
      ⟨{orTerm (Term.var p) (Term.var q), notTerm (Term.var p)}, Term.var q⟩ := rfl

@[simp]
theorem hBkRule21_eq (p q r : P) :
    hBkRule21 p q r =
      ⟨{orTerm (Term.var p) (orTerm (Term.var q) (Term.var r))},
        orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hBkRule22_eq (p : P) :
    hBkRule22 p = ⟨{orTerm (Term.var p) (Term.var p)}, Term.var p⟩ := rfl

@[simp]
theorem hBkRule23_eq (p q : P) :
    hBkRule23 p q =
      ⟨{orTerm (Term.var p) (Term.var q)}, orTerm (Term.var q) (Term.var p)⟩ := rfl

@[simp]
theorem hBkRule24_eq (p q r : P) :
    hBkRule24 p q r =
      ⟨{orTerm (Term.var p) (Term.var q), Term.var r},
        orTerm (notTerm (Term.var p)) (Term.var r)⟩ := rfl

/-- The 23 non-explosion base schemas $\mathbf{BK}_2$–$\mathbf{BK}_{24}$ of
$\mathcal{H}_{\mathbf{BK}}$. -/
def hBkNon1StarBase (p q r : P) : Set (SetFmlaRule sigInfec P) :=
  {hBkRule2 p, hBkRule3 p, hBkRule4 p q, hBkRule5 p q, hBkRule6 p q, hBkRule7 p q,
    hBkRule8Star p q, hBkRule9Star p q, hBkRule10 p q, hBkRule11 p q, hBkRule12 p q,
    hBkRule13 p q, hBkRule14 p q, hBkRule15Star p q, hBkRule16Star p q, hBkRule17 p q,
    hBkRule18 p q, hBkRule19 p q, hBkRule20 p q, hBkRule21 p q r, hBkRule22 p,
    hBkRule23 p q, hBkRule24 p q r}

/-- Definitional characterization of `hBkNon1StarBase p q r`. -/
theorem hBkNon1StarBase_def (p q r : P) :
    hBkNon1StarBase p q r =
      {hBkRule2 p, hBkRule3 p, hBkRule4 p q, hBkRule5 p q, hBkRule6 p q, hBkRule7 p q,
        hBkRule8Star p q, hBkRule9Star p q, hBkRule10 p q, hBkRule11 p q, hBkRule12 p q,
        hBkRule13 p q, hBkRule14 p q, hBkRule15Star p q, hBkRule16Star p q, hBkRule17 p q,
        hBkRule18 p q, hBkRule19 p q, hBkRule20 p q, hBkRule21 p q r, hBkRule22 p,
        hBkRule23 p q, hBkRule24 p q r} := rfl

/-- The finite 47-schema $\textsc{Set-Fmla}$ Hilbert calculus $\mathcal{H}_{\mathbf{BK}}$
(`bk.tex`, `def:bksetfmla`): `hBkRule1Star p q`, the 23 non-explosion schemas
`hBkNon1StarBase p q r`, and their `orLiftRule s` lifts along variable `s`. -/
def hBk (p q r s : P) : SetFmlaCalculus sigInfec P where
  schemas :=
    insert (hBkRule1Star p q) (hBkNon1StarBase p q r ∪ (orLiftRule s '' hBkNon1StarBase p q r))

/-- Definitional characterization of `(hBk p q r s).schemas`. -/
theorem hBk_schemas_def (p q r s : P) :
    (hBk p q r s).schemas =
      insert (hBkRule1Star p q)
        (hBkNon1StarBase p q r ∪ (orLiftRule s '' hBkNon1StarBase p q r)) := rfl

private theorem hBkNon1StarBase_satisfiesContainment (p q r : P) :
    ∀ ru ∈ hBkNon1StarBase p q r, SatisfiesContainmentCondition ru := by
  intro ru hru
  rw [hBkNon1StarBase_def] at hru
  rcases hru with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [satisfiesContainmentCondition_iff]
    intro x hx
    simp only [hBkRule2_eq, hBkRule3_eq, hBkRule4_eq, hBkRule5_eq, hBkRule6_eq, hBkRule7_eq,
      hBkRule8Star_eq, hBkRule9Star_eq, hBkRule10_eq, hBkRule11_eq, hBkRule12_eq, hBkRule13_eq,
      hBkRule14_eq, hBkRule15Star_eq, hBkRule16Star_eq, hBkRule17_eq, hBkRule18_eq, hBkRule19_eq,
      hBkRule20_eq, hBkRule21_eq, hBkRule22_eq, hBkRule23_eq, hBkRule24_eq,
      vars_notTerm, vars_andTerm, vars_orTerm, Term.vars_var, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_insert_iff, exists_prop,
      exists_eq_or_imp, exists_eq_left] at hx ⊢
    tauto

/-- `hBkRule1Star p q` fails `SatisfiesContainmentCondition` whenever `p ≠ q`. -/
theorem hBkRule1Star_not_satisfiesContainment {p q : P} (hpq : p ≠ q) :
    ¬ SatisfiesContainmentCondition (hBkRule1Star p q) := by
  intro hcont
  rw [satisfiesContainmentCondition_iff, hBkRule1Star_eq] at hcont
  have hqU := hcont (by rw [Term.vars_var]; exact Set.mem_singleton q)
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop] at hqU
  rcases hqU with ⟨γ, rfl | rfl, hqγ⟩
  · rw [Term.vars_var, Set.mem_singleton_iff] at hqγ
    exact hpq hqγ.symm
  · rw [vars_notTerm, Term.vars_var, Set.mem_singleton_iff] at hqγ
    exact hpq hqγ.symm

/-- Equivalence with the containment-filtered characterization from `bk.tex` (`def:bksetfmla`):
adding `orLiftRule s` for all rules satisfying `SatisfiesContainmentCondition` produces the exact
same schema set as `hBk p q r s` when `p ≠ q`. -/
theorem hBk_schemas_eq_containmentFilter {p q r s : P} (hpq : p ≠ q) :
    (hBk p q r s).schemas =
      (insert (hBkRule1Star p q) (hBkNon1StarBase p q r)) ∪
        (orLiftRule s '' {ru ∈ insert (hBkRule1Star p q) (hBkNon1StarBase p q r) |
          SatisfiesContainmentCondition ru}) := by
  ext x
  rw [hBk_schemas_def]
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro (rfl | hx | ⟨ru, hru, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr ⟨ru, ⟨Or.inr hru, hBkNon1StarBase_satisfiesContainment p q r ru hru⟩, rfl⟩
  · rintro ((rfl | hx) | ⟨ru, ⟨rfl | hru, hcont⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hx)
    · exact False.elim (hBkRule1Star_not_satisfiesContainment hpq hcont)
    · exact Or.inr (Or.inr ⟨ru, hru, rfl⟩)

/-- `hBk p q r s` has finite premise sets (`IsFinitary`). -/
theorem hBk_isFinitary (p q r s : P) : (hBk p q r s).IsFinitary := by
  have hbase_fin : ∀ ru ∈ hBkNon1StarBase p q r, ru.premises.Finite := by
    intro ru hru
    rw [hBkNon1StarBase_def] at hru
    rcases hru with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact (Set.finite_singleton _).insert _
    · exact (Set.finite_singleton _).insert _
    · exact (Set.finite_singleton _).insert _
    · exact (Set.finite_singleton _).insert _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact (Set.finite_singleton _).insert _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact (Set.finite_singleton _).insert _
    · exact (Set.finite_singleton _).insert _
    · exact (Set.finite_singleton _).insert _
    · exact (Set.finite_singleton _).insert _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact Set.finite_singleton _
    · exact (Set.finite_singleton _).insert _
  rintro x hx
  rw [hBk_schemas_def] at hx
  rcases hx with rfl | hx | ⟨ru, hru, rfl⟩
  · exact (Set.finite_singleton _).insert _
  · exact hbase_fin x hx
  · exact (hbase_fin ru hru).image _

/-- `hBk p q r s` is presented by finitely many rule schemas. -/
theorem hBk_finite_schemas (p q r s : P) : (hBk p q r s).schemas.Finite := by
  have hbase_finite : (hBkNon1StarBase p q r).Finite := by
    rw [hBkNon1StarBase_def]
    iterate 22 apply Set.Finite.insert
    exact Set.finite_singleton _
  rw [hBk_schemas_def]
  exact (hbase_finite.union (hbase_finite.image _)).insert _

end BkSetFmlaDefs

/-! ### Soundness of $\mathcal{H}_{\mathbf{BK}}$ (`lem:soundness`) -/

section BkSetFmlaSoundness

variable {P : Type*}

private lemma hBkNon1StarBase_nonempty_premises (p q r : P) :
    ∀ ru ∈ hBkNon1StarBase p q r, ru.premises.Nonempty := by
  intro ru hru
  rw [hBkNon1StarBase_def] at hru
  rcases hru with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact Set.singleton_nonempty _ | exact Set.insert_nonempty _ _

private lemma hBkNon1StarBase_cl_sound (p q r : P) :
    ∀ ru ∈ hBkNon1StarBase p q r, clMat.setFmlaRel P ru.premises ru.conclusion := by
  intro ru hru
  rw [hBkNon1StarBase_def] at hru
  rcases hru with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v hv
    simp only [hBkRule2_eq, hBkRule3_eq, hBkRule4_eq, hBkRule5_eq, hBkRule6_eq, hBkRule7_eq,
      hBkRule8Star_eq, hBkRule9Star_eq, hBkRule10_eq, hBkRule11_eq, hBkRule12_eq, hBkRule13_eq,
      hBkRule14_eq, hBkRule15Star_eq, hBkRule16Star_eq, hBkRule17_eq, hBkRule18_eq, hBkRule19_eq,
      hBkRule20_eq, hBkRule21_eq, hBkRule22_eq, hBkRule23_eq, hBkRule24_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      realize_notTerm_bool, realize_andTerm_bool, realize_orTerm_bool, Term.realize_var,
      mem_clMat_designated_iff] at hv ⊢
    cases hv_p : v p <;> cases hv_q : v q <;> cases hv_r : v r <;> simp_all

private lemma orLiftRule_cl_sound (s : P) {ru : SetFmlaRule sigInfec P}
    (hcl : clMat.setFmlaRel P ru.premises ru.conclusion) :
    clMat.setFmlaRel P (orLiftRule s ru).premises (orLiftRule s ru).conclusion := by
  rw [LogicalMatrix.setFmlaRel_iff] at hcl ⊢
  intro v hv
  rw [orLiftRule_conclusion, realize_orTerm_bool, Term.realize_var, mem_clMat_designated_iff,
    Bool.or_eq_true]
  by_cases hvs : v s = true
  · exact Or.inl hvs
  · right
    refine (mem_clMat_designated_iff _).mp (hcl v fun γ hγ ↦ ?_)
    have hor := hv _ (by rw [orLiftRule_premises]; exact ⟨γ, hγ, rfl⟩)
    rw [realize_orTerm_bool, Term.realize_var, mem_clMat_designated_iff, Bool.or_eq_true] at hor
    rcases hor with h | h
    · exact False.elim (hvs h)
    · exact (mem_clMat_designated_iff _).mpr h

private lemma orLiftRule_satisfiesContainment (s : P) {ru : SetFmlaRule sigInfec P}
    (hcont : SatisfiesContainmentCondition ru) (hne : ru.premises.Nonempty) :
    SatisfiesContainmentCondition (orLiftRule s ru) := by
  rw [satisfiesContainmentCondition_iff, orLiftRule_conclusion, vars_orTerm, Term.vars_var]
  intro x hx
  rw [Set.mem_union, Set.mem_singleton_iff] at hx
  rcases hx with rfl | hxc
  · obtain ⟨γ₀, hγ₀⟩ := hne
    refine Set.mem_biUnion (by rw [orLiftRule_premises]; exact ⟨γ₀, hγ₀, rfl⟩) ?_
    rw [vars_orTerm, Term.vars_var]
    exact Or.inl rfl
  · have hxU := hcont hxc
    rw [Set.mem_iUnion₂] at hxU
    rcases hxU with ⟨γ, hγ, hxγ⟩
    refine Set.mem_biUnion (by rw [orLiftRule_premises]; exact ⟨γ, hγ, rfl⟩) ?_
    rw [vars_orTerm]
    exact Or.inr hxγ

/-- **Soundness of $\mathcal{H}_{\mathbf{BK}}$** (`bk.tex`, `lem:soundness`):
every schema of `hBk p q r s` is sound for `bkMat` (via `hBkRule1Star`'s contradictory premises and
`bk_eq_right_variable_inclusion_cl` for the containment-satisfying rules). -/
theorem hBk_soundForMatrix (p q r s : P) : (hBk p q r s).SoundForMatrix bkMat := by
  rw [SetFmlaCalculus.soundForMatrix_iff]
  intro ru hru
  rw [hBk_schemas_def] at hru
  rcases hru with rfl | hbase | ⟨ru₀, hru₀, rfl⟩
  · rw [LogicalMatrix.setFmlaRel_iff]
    intro v hv
    have h1 := hv _ (by rw [hBkRule1Star_eq]; exact Set.mem_insert _ _)
    have h2 := hv _ (by rw [hBkRule1Star_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [Term.realize_var, realize_notTerm_wk, mem_bkMat_designated_iff] at h1 h2
    rw [h1, WeakKleeneVal.not_t] at h2
    cases h2
  · exact (bk_eq_right_variable_inclusion_cl ru.premises ru.conclusion).mpr
      (Or.inl ⟨hBkNon1StarBase_cl_sound p q r ru hbase,
        hBkNon1StarBase_satisfiesContainment p q r ru hbase⟩)
  · exact (bk_eq_right_variable_inclusion_cl _ _).mpr
      (Or.inl ⟨orLiftRule_cl_sound s (hBkNon1StarBase_cl_sound p q r ru₀ hru₀),
        orLiftRule_satisfiesContainment s (hBkNon1StarBase_satisfiesContainment p q r ru₀ hru₀)
          (hBkNon1StarBase_nonempty_premises p q r ru₀ hru₀)⟩)

/-- Soundness of `SetFmlaProvable (hBk p q r s)` with respect to `bkMat.setFmlaRel P`. -/
theorem hBk_sound (p q r s : P) {Γ : Set (sigInfec.Term P)} {φ : sigInfec.Term P}
    (hd : SetFmlaProvable (hBk p q r s) Γ φ) : bkMat.setFmlaRel P Γ φ :=
  SetFmlaCalculus.sound (hBk_soundForMatrix p q r s) hd

end BkSetFmlaSoundness

/-! ### Derived Rules $\mathbf{BK}_{25}$–$\mathbf{BK}_{28}$, Lifting, and Contextual Deduction -/

section BkLiftingAndPropDeduction

variable {P : Type*}

private lemma ne_hBkRule1Star_of_singleton_premises {p q : P} {ru : SetFmlaRule sigInfec P}
    {t : sigInfec.Term P} (hp : ru.premises = {t}) (hne : Term.var p ≠ t) :
    ru ≠ hBkRule1Star p q := by
  intro heq
  have hm : Term.var p ∈ (hBkRule1Star p q).premises := by
    rw [hBkRule1Star_eq]; exact Set.mem_insert _ _
  rw [← congrArg SetFmlaRule.premises heq, hp, Set.mem_singleton_iff] at hm
  exact absurd hm hne

/-- Every non-explosion base schema belongs to `hBk` after erasing `hBkRule1Star p q`. -/
theorem hBk_mem_erase_oneStar_of_non1Star (p q r s : P) (ru : SetFmlaRule sigInfec P)
    (hru : ru ∈ hBkNon1StarBase p q r) :
    ru ∈ ((hBk p q r s).erase (hBkRule1Star p q)).schemas := by
  rw [SetFmlaCalculus.schemas_erase, Set.mem_sdiff, hBk_schemas_def]
  refine ⟨Or.inr (Or.inl hru), fun heq ↦ ?_⟩
  rw [hBkNon1StarBase_def] at hru
  rcases hru with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (notTerm_ne_var _ _)
  · exact ne_hBkRule1Star_of_singleton_premises (congrArg SetFmlaRule.premises (hBkRule3_eq p))
      (var_ne_notTerm _ _) heq
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (andTerm_ne_var _ _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (notTerm_ne_var _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (notTerm_ne_var _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (notTerm_ne_var _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact ne_hBkRule1Star_of_singleton_premises (congrArg SetFmlaRule.premises (hBkRule10_eq p q))
      (var_ne_andTerm _ _ _) heq
  · exact ne_hBkRule1Star_of_singleton_premises (congrArg SetFmlaRule.premises (hBkRule11_eq p q))
      (var_ne_andTerm _ _ _) heq
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (notTerm_ne_var _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (notTerm_ne_var _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (notTerm_ne_var _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · have hm : Term.var p ∈ (hBkRule1Star p q).premises := by
      rw [hBkRule1Star_eq]; exact Set.mem_insert _ _
    rw [← congrArg SetFmlaRule.premises heq, hBkRule20_eq] at hm
    rcases Set.mem_insert_iff.mp hm with h1 | h2
    · exact absurd h1 (var_ne_orTerm _ _ _)
    · exact absurd (Set.mem_singleton_iff.mp h2) (var_ne_notTerm _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact ne_hBkRule1Star_of_singleton_premises (congrArg SetFmlaRule.premises (hBkRule22_eq p))
      (var_ne_orTerm _ _ _) heq
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)
  · exact absurd (congrArg SetFmlaRule.conclusion heq) (orTerm_ne_var _ _ _)

private lemma orLift_mem_hBk_erase_oneStar {p q r s : P} {ru : SetFmlaRule sigInfec P}
    (hru : ru ∈ hBkNon1StarBase p q r) :
    orLiftRule s ru ∈ ((hBk p q r s).erase (hBkRule1Star p q)).schemas := by
  rw [SetFmlaCalculus.schemas_erase, Set.mem_sdiff, hBk_schemas_def]
  refine ⟨Or.inr (Or.inr ⟨ru, hru, rfl⟩), fun heq ↦ ?_⟩
  have hc := congrArg SetFmlaRule.conclusion heq
  rw [orLiftRule_conclusion, hBkRule1Star_eq] at hc
  exact absurd hc (orTerm_ne_var _ _ _)

private lemma hBkNon1StarBase_vars_subset (p q r : P) :
    ∀ ru ∈ hBkNon1StarBase p q r, ∀ φ ∈ insert ru.conclusion ru.premises,
      φ.vars ⊆ ({p, q, r} : Set P) := by
  have hp_sub : (Term.var p : sigInfec.Term P).vars ⊆ ({p, q, r} : Set P) := by
    rw [Term.vars_var]; exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hq_sub : (Term.var q : sigInfec.Term P).vars ⊆ ({p, q, r} : Set P) := by
    rw [Term.vars_var]
    exact Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hr_sub : (Term.var r : sigInfec.Term P).vars ⊆ ({p, q, r} : Set P) := by
    rw [Term.vars_var]
    exact Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hnot : ∀ {a : sigInfec.Term P}, a.vars ⊆ ({p, q, r} : Set P) →
      (notTerm a).vars ⊆ ({p, q, r} : Set P) := by
    intro a ha; rw [vars_notTerm]; exact ha
  have hand : ∀ {a b : sigInfec.Term P},
      a.vars ⊆ ({p, q, r} : Set P) → b.vars ⊆ ({p, q, r} : Set P) →
      (andTerm a b).vars ⊆ ({p, q, r} : Set P) := by
    intro a b ha hb; rw [vars_andTerm]; exact Set.union_subset ha hb
  have hor : ∀ {a b : sigInfec.Term P},
      a.vars ⊆ ({p, q, r} : Set P) → b.vars ⊆ ({p, q, r} : Set P) →
      (orTerm a b).vars ⊆ ({p, q, r} : Set P) := by
    intro a b ha hb; rw [vars_orTerm]; exact Set.union_subset ha hb
  intro ru hru φ hφ
  rw [hBkNon1StarBase_def] at hru
  rcases hru with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hφ with rfl | rfl <;> first | exact hnot (hnot hp_sub) | exact hp_sub
  · rcases hφ with rfl | rfl <;> first | exact hp_sub | exact hnot (hnot hp_sub)
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hand hp_sub hq_sub | exact hp_sub | exact hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hnot (hand hp_sub hq_sub) | exact hnot hp_sub | exact hnot hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hnot (hand hp_sub hq_sub) | exact hnot hp_sub | exact hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hnot (hand hp_sub hq_sub) | exact hp_sub | exact hnot hq_sub
  · rcases hφ with rfl | rfl <;>
      first | exact hor (hnot hp_sub) hp_sub | exact hnot (hand hp_sub hq_sub)
  · rcases hφ with rfl | rfl <;>
      first | exact hor (hnot hq_sub) hq_sub | exact hnot (hand hp_sub hq_sub)
  · rcases hφ with rfl | rfl <;> first | exact hp_sub | exact hand hp_sub hq_sub
  · rcases hφ with rfl | rfl <;> first | exact hq_sub | exact hand hp_sub hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hnot (hor hp_sub hq_sub) | exact hnot hp_sub | exact hnot hq_sub
  · rcases hφ with rfl | rfl <;> first | exact hnot hp_sub | exact hnot (hor hp_sub hq_sub)
  · rcases hφ with rfl | rfl <;> first | exact hnot hq_sub | exact hnot (hor hp_sub hq_sub)
  · rcases hφ with rfl | rfl <;> first | exact hor hp_sub (hnot hp_sub) | exact hor hp_sub hq_sub
  · rcases hφ with rfl | rfl <;> first | exact hor hq_sub (hnot hq_sub) | exact hor hp_sub hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hor hp_sub hq_sub | exact hnot hp_sub | exact hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hor hp_sub hq_sub | exact hp_sub | exact hnot hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hor hp_sub hq_sub | exact hp_sub | exact hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hq_sub | exact hor hp_sub hq_sub | exact hnot hp_sub
  · rcases hφ with rfl | rfl <;>
      first | exact hor (hor hp_sub hq_sub) hr_sub | exact hor hp_sub (hor hq_sub hr_sub)
  · rcases hφ with rfl | rfl <;> first | exact hp_sub | exact hor hp_sub hp_sub
  · rcases hφ with rfl | rfl <;> first | exact hor hq_sub hp_sub | exact hor hp_sub hq_sub
  · rcases hφ with rfl | rfl | rfl <;>
      first | exact hor (hnot hp_sub) hr_sub | exact hor hp_sub hq_sub | exact hr_sub

private lemma hBk_s_fresh_non1Star {p q r s : P} (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) :
    ∀ ru ∈ hBkNon1StarBase p q r, ∀ φ ∈ insert ru.conclusion ru.premises, s ∉ φ.vars := by
  intro ru hru φ hφ hs
  have hs' := hBkNon1StarBase_vars_subset p q r ru hru φ hφ hs
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
  rcases hs' with rfl | rfl | rfl
  · exact hps rfl
  · exact hqs rfl
  · exact hrs rfl

/-- Applies a single-premise schema `ru ∈ H.schemas` along substitution `σ`. -/
theorem hBk_apply_rule1 {H : SetFmlaCalculus sigInfec P} {ru : SetFmlaRule sigInfec P}
    (hru : ru ∈ H.schemas) {a δ : sigInfec.Term P} (heq : ru = ⟨{a}, δ⟩)
    (σ : P → sigInfec.Term P) {Γ : Set (sigInfec.Term P)}
    (hd : SetFmlaProvable H Γ (a.subst σ)) :
    SetFmlaProvable H Γ (δ.subst σ) := by
  subst heq
  refine SetFmlaDeriv.rule σ hru fun γ hγ ↦ ?_
  rw [Set.mem_singleton_iff] at hγ
  subst hγ
  exact hd

/-- Applies a two-premise schema `ru ∈ H.schemas` along substitution `σ`. -/
theorem hBk_apply_rule2 {H : SetFmlaCalculus sigInfec P} {ru : SetFmlaRule sigInfec P}
    (hru : ru ∈ H.schemas) {a₁ a₂ δ : sigInfec.Term P} (heq : ru = ⟨{a₁, a₂}, δ⟩)
    (σ : P → sigInfec.Term P) {Γ : Set (sigInfec.Term P)}
    (hd₁ : SetFmlaProvable H Γ (a₁.subst σ))
    (hd₂ : SetFmlaProvable H Γ (a₂.subst σ)) :
    SetFmlaProvable H Γ (δ.subst σ) := by
  subst heq
  refine SetFmlaDeriv.rule σ hru fun γ hγ ↦ ?_
  rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
  · exact hd₁
  · rw [Set.mem_singleton_iff.mp hγ']
    exact hd₂

/-- Derived instance of $\mathbf{BK}_2$ ($\{A\} / \neg\neg A$) in
`((hBk p q r s).erase (hBkRule1Star p q))`. -/
theorem hBk_rule2_erase {p q r s : P} {Γ : Set (sigInfec.Term P)} {A : sigInfec.Term P}
    (hd : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ A) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm (notTerm A)) := by
  simpa only [subst_notTerm, subst_var_eq] using
    hBk_apply_rule1
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule2 p)
        (by rw [hBkNon1StarBase_def]; exact Set.mem_insert _ _))
      (hBkRule2_eq p) (fun _ ↦ A) (by simpa only [subst_var_eq] using hd)

/-- Derived instance of $\mathbf{BK}_3$ ($\{\neg\neg A\} / A$) in
`((hBk p q r s).erase (hBkRule1Star p q))`. -/
theorem hBk_rule3_erase {p q r s : P} {Γ : Set (sigInfec.Term P)} {A : sigInfec.Term P}
    (hd : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm (notTerm A))) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ A := by
  simpa only [subst_var_eq] using
    hBk_apply_rule1
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule3 p)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule3_eq p) (fun _ ↦ A) (by simpa only [subst_notTerm, subst_var_eq] using hd)

/-- Derived instance of $\mathbf{BK}_{20}$ ($\{A \lor B, \neg A\} / B$) in
`((hBk p q r s).erase (hBkRule1Star p q))`. -/
theorem hBk_rule20_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h1 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A B))
    (h2 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm A)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ B := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then A else B
  have hσp : σ p = A := by simp only [σ, ↓reduceIte]
  have hσq : σ q = B := by simp only [σ, hpq.symm, ↓reduceIte]
  simpa only [subst_var_eq, hσq] using
    hBk_apply_rule2
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule20 p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule20_eq p q) σ
      (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using h1)
      (by simpa only [subst_notTerm, subst_var_eq, hσp] using h2)

/-- Derived instance of $\mathbf{BK}_{21}$ ($\{A \lor (B \lor C)\} / (A \lor B) \lor C$) in
`((hBk p q r s).erase (hBkRule1Star p q))`. -/
theorem hBk_rule21_erase {p q r s : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Γ : Set (sigInfec.Term P)} {A B C : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A (orTerm B C))) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm (orTerm A B) C) := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then A else if x = q then B else C
  have hσp : σ p = A := by simp only [σ, ↓reduceIte]
  have hσq : σ q = B := by simp only [σ, hpq.symm, ↓reduceIte]
  have hσr : σ r = C := by simp only [σ, hpr.symm, hqr.symm, ↓reduceIte]
  simpa only [subst_orTerm, subst_var_eq, hσp, hσq, hσr] using
    hBk_apply_rule1
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule21 p q r)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule21_eq p q r) σ (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq, hσr] using h)

/-- Derived instance of $\mathbf{BK}_{23}$ ($\{A \lor B\} / B \lor A$) in
`((hBk p q r s).erase (hBkRule1Star p q))`. -/
theorem hBk_rule23_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A B)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm B A) := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then A else B
  have hσp : σ p = A := by simp only [σ, ↓reduceIte]
  have hσq : σ q = B := by simp only [σ, hpq.symm, ↓reduceIte]
  simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using
    hBk_apply_rule1
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule23 p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule23_eq p q) σ (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using h)

/-- Derived instance of $\mathbf{BK}_{24}$ ($\{A \lor B, C\} / \neg A \lor C$) in
`((hBk p q r s).erase (hBkRule1Star p q))`. -/
theorem hBk_rule24_erase {p q r s : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Γ : Set (sigInfec.Term P)} {A B C : sigInfec.Term P}
    (h1 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A B))
    (h2 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ C) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm (notTerm A) C) := by
  classical
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then A else if x = q then B else C
  have hσp : σ p = A := by simp only [σ, ↓reduceIte]
  have hσq : σ q = B := by simp only [σ, hpq.symm, ↓reduceIte]
  have hσr : σ r = C := by simp only [σ, hpr.symm, hqr.symm, ↓reduceIte]
  simpa only [subst_orTerm, subst_notTerm, subst_var_eq, hσp, hσr] using
    hBk_apply_rule2
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule24 p q r)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule24_eq p q r) σ
      (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using h1)
      (by simpa only [subst_var_eq, hσr] using h2)

/-- **Derived Rule $\mathbf{BK}_{26}$** (`bk.tex`, `prop:basic_deriv_rules_bk`):
modus ponens $\{A \to B, A\} / B$, derivable without $\mathbf{BK}_{1\star}$. -/
theorem hBk_derive_rule26 {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (hImp : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (impTerm A B))
    (hA : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ A) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ B := by
  rw [impTerm_eq] at hImp
  exact hBk_rule20_erase hpq hImp (hBk_rule2_erase hA)

/-- **Derived Rule $\mathbf{BK}_{27}$** (`bk.tex`, `prop:basic_deriv_rules_bk`):
reverse associativity $\{(A \lor B) \lor C\} / A \lor (B \lor C)$, derivable without
$\mathbf{BK}_{1\star}$. -/
theorem hBk_derive_rule27 {p q r s : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Γ : Set (sigInfec.Term P)} {A B C : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm (orTerm A B) C)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A (orTerm B C)) :=
  hBk_rule23_erase hpq
    (hBk_rule21_erase hpq hpr hqr
      (hBk_rule23_erase hpq
        (hBk_rule21_erase hpq hpr hqr (hBk_rule23_erase hpq h))))

/-- Formula-level $\lor$-lifting admissibility inside `(hBk p q r s).erase (hBkRule1Star p q)`
for arbitrary prefix formula `D`. -/
theorem hBk_orLift_formula_without_oneStar {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (D : sigInfec.Term P) {Γ : Set (sigInfec.Term P)} {φ : sigInfec.Term P}
    (hd : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ φ) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      ((fun γ ↦ orTerm D γ) '' Γ) (orTerm D φ) := by
  classical
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  rw [setFmlaProvable_iff] at hd
  induction hd with
  | hyp h => exact SetFmlaDeriv.refl H₀ ⟨_, h, rfl⟩
  | @rule ru σ hru _ ih =>
    rw [SetFmlaCalculus.schemas_erase, Set.mem_sdiff, hBk_schemas_def] at hru
    rcases hru.1 with rfl | hbase | ⟨ru₀, hru₀, rfl⟩
    · exact False.elim (hru.2 rfl)
    · let σ' : P → sigInfec.Term P := fun x ↦ if x = s then D else σ x
      have hσ's : σ' s = D := by simp only [σ', ↓reduceIte]
      have hσ'_eq : ∀ χ ∈ insert ru.conclusion ru.premises, χ.subst σ' = χ.subst σ := fun χ hχ ↦
        Term.subst_eqOn fun x hx ↦ by
          have hne : x ≠ s := fun heq ↦
            hBk_s_fresh_non1Star hps hqs hrs ru hbase χ hχ (heq ▸ hx)
          simp only [σ', hne, ↓reduceIte]
      have hrule : SetFmlaProvable H₀ ((fun γ ↦ orTerm D γ) '' Γ)
          ((orLiftRule s ru).conclusion.subst σ') := by
        refine SetFmlaDeriv.rule σ' (orLift_mem_hBk_erase_oneStar hbase) ?_
        rintro _ ⟨γ, hγ, rfl⟩
        rw [subst_orTerm, subst_var_eq, hσ's, hσ'_eq γ (Or.inr hγ)]
        exact ih γ hγ
      rw [orLiftRule_conclusion, subst_orTerm, subst_var_eq, hσ's,
        hσ'_eq ru.conclusion (Or.inl rfl)] at hrule
      exact hrule
    · let σ' : P → sigInfec.Term P := fun x ↦ if x = s then orTerm D (σ s) else σ x
      have hσ's : σ' s = orTerm D (σ s) := by simp only [σ', ↓reduceIte]
      have hσ'_eq : ∀ χ ∈ insert ru₀.conclusion ru₀.premises, χ.subst σ' = χ.subst σ :=
        fun χ hχ ↦ Term.subst_eqOn fun x hx ↦ by
          have hne : x ≠ s := fun heq ↦
            hBk_s_fresh_non1Star hps hqs hrs ru₀ hru₀ χ hχ (heq ▸ hx)
          simp only [σ', hne, ↓reduceIte]
      have hstep : SetFmlaProvable H₀ ((fun γ ↦ orTerm D γ) '' Γ)
          ((orLiftRule s ru₀).conclusion.subst σ') := by
        refine SetFmlaDeriv.rule σ' (orLift_mem_hBk_erase_oneStar hru₀) ?_
        rintro _ ⟨γ, hγ, rfl⟩
        dsimp only
        rw [subst_orTerm, subst_var_eq, hσ's, hσ'_eq γ (Or.inr hγ)]
        have hih := ih (orTerm (Term.var s) γ) ⟨γ, hγ, rfl⟩
        rw [subst_orTerm, subst_var_eq] at hih
        exact hBk_rule21_erase hpq hpr hqr hih
      rw [orLiftRule_conclusion, subst_orTerm, subst_var_eq, hσ's,
        hσ'_eq ru₀.conclusion (Or.inl rfl)] at hstep
      rw [orLiftRule_conclusion, subst_orTerm, subst_var_eq]
      exact hBk_derive_rule27 hpq hpr hqr hstep

/-- Cut-combined single-premise $\lor$-lifting helper inside
`(hBk p q r s).erase (hBkRule1Star p q)`. -/
theorem hBk_orLift_singleton_cut {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (D : sigInfec.Term P) {Γ : Set (sigInfec.Term P)} {X Y : sigInfec.Term P}
    (hDX : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm D X))
    (hXY : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) {X} Y) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm D Y) := by
  have hstep := hBk_orLift_formula_without_oneStar hpq hpr hqr hps hqs hrs D hXY
  simp only [Set.image_singleton] at hstep
  exact SetFmlaDeriv.cut hstep fun γ hγ ↦ by
    rw [Set.mem_singleton_iff.mp hγ]
    exact hDX

/-- Cut-combined two-premise $\lor$-lifting helper inside
`(hBk p q r s).erase (hBkRule1Star p q)`. -/
theorem hBk_orLift_pair_cut {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (D : sigInfec.Term P) {Γ : Set (sigInfec.Term P)} {X Y Z : sigInfec.Term P}
    (hDX : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm D X))
    (hDY : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm D Y))
    (hXYZ : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) {X, Y} Z) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm D Z) := by
  refine SetFmlaDeriv.cut
    (hBk_orLift_formula_without_oneStar hpq hpr hqr hps hqs hrs D hXYZ) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
  · exact hDX
  · rw [Set.mem_singleton_iff.mp hγ']
    exact hDY

/-- **Lifting Primitive Rules by $\lor$ (`lem:liftedderivableor`, `bk.tex`)**:
for every primitive rule `ru` of `hBk p q r s` other than `hBkRule1Star p q` and every variable
`t : P`, `orLiftRule t ru` is derivable in `(hBk p q r s).erase (hBkRule1Star p q)`. -/
theorem hBk_orLift_erase_oneStar {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {ru : SetFmlaRule sigInfec P}
    (hru : ru ∈ ((hBk p q r s).erase (hBkRule1Star p q)).schemas) (t : P) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (orLiftRule t ru).premises (orLiftRule t ru).conclusion :=
  hBk_orLift_formula_without_oneStar hpq hpr hqr hps hqs hrs (Term.var t)
    (SetFmlaDeriv.rule_base hru fun _ h ↦ SetFmlaDeriv.refl _ h)

/-- **Lifting Primitive Rules by $\to$ (`coro:liftderivableimp`, `bk.tex`)**:
for every primitive rule `ru` of `hBk p q r s` other than `hBkRule1Star p q` and every variable
`t : P`, `impLiftRule t ru` is derivable in `(hBk p q r s).erase (hBkRule1Star p q)`. -/
theorem hBk_impLift_erase_oneStar {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {ru : SetFmlaRule sigInfec P}
    (hru : ru ∈ ((hBk p q r s).erase (hBkRule1Star p q)).schemas) (t : P) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (impLiftRule t ru).premises (impLiftRule t ru).conclusion := by
  simpa only [impLiftRule_premises, impLiftRule_conclusion, impTerm_eq] using
    hBk_orLift_formula_without_oneStar hpq hpr hqr hps hqs hrs (notTerm (Term.var t))
      (SetFmlaDeriv.rule_base hru fun _ h ↦ SetFmlaDeriv.refl _ h)

/-- **Lifting Derivable `1★`-Free Rules (`coro:lift_derivable_rules`, `bk.tex`)**:
every rule derivable in `hBk p q r s` without applying `hBkRule1Star p q` has both its
$\lor$-lifted and $\to$-lifted versions derivable without applying `hBkRule1Star p q`. -/
theorem hBk_lift_derivable_without_oneStar {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (ru : SetFmlaRule sigInfec P)
    (hd : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) ru.premises ru.conclusion)
    (t : P) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
        (orLiftRule t ru).premises (orLiftRule t ru).conclusion ∧
      SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
        (impLiftRule t ru).premises (impLiftRule t ru).conclusion :=
  ⟨hBk_orLift_formula_without_oneStar hpq hpr hqr hps hqs hrs (Term.var t) hd, by
    simpa only [impLiftRule_premises, impLiftRule_conclusion, impTerm_eq] using
      hBk_orLift_formula_without_oneStar hpq hpr hqr hps hqs hrs (notTerm (Term.var t)) hd⟩

/-- **Derived Rule $\mathbf{BK}_{25}$** (`bk.tex`, `prop:basic_deriv_rules_bk`):
$\{A \lor B\} / A \to (A \lor B)$, derivable without $\mathbf{BK}_{1\star}$. -/
theorem hBk_derive_rule25 {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A B)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (impTerm A (orTerm A B)) := by
  classical
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  let σAB : P → sigInfec.Term P := fun x ↦ if x = p then A else B
  have hσABp : σAB p = A := by simp only [σAB, ↓reduceIte]
  have hσABq : σAB q = B := by simp only [σAB, hpq.symm, ↓reduceIte]
  have h2 : SetFmlaProvable H₀ Γ (orTerm A (notTerm A)) := by
    simpa only [subst_orTerm, subst_notTerm, subst_var_eq, hσABp] using
      hBk_apply_rule1
        (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule15Star p q)
          (by rw [hBkNon1StarBase_def]; tauto))
        (hBkRule15Star_eq p q) σAB
        (by simpa only [subst_orTerm, subst_var_eq, hσABp, hσABq] using h)
  let σ3 : P → sigInfec.Term P := fun x ↦ if x = p then orTerm A B else orTerm A (notTerm A)
  have hσ3p : σ3 p = orTerm A B := by simp only [σ3, ↓reduceIte]
  have hσ3q : σ3 q = orTerm A (notTerm A) := by simp only [σ3, hpq.symm, ↓reduceIte]
  have h3 : SetFmlaProvable H₀ Γ (orTerm (orTerm A B) (orTerm A (notTerm A))) := by
    simpa only [subst_orTerm, subst_var_eq, hσ3p, hσ3q] using
      hBk_apply_rule2
        (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule19 p q)
          (by rw [hBkNon1StarBase_def]; tauto))
        (hBkRule19_eq p q) σ3 (by simpa only [subst_var_eq, hσ3p] using h)
        (by simpa only [subst_var_eq, hσ3q] using h2)
  have h4 : SetFmlaProvable H₀ Γ (orTerm (notTerm A) (orTerm (orTerm A B) A)) :=
    hBk_rule23_erase hpq (hBk_rule21_erase hpq hpr hqr h3)
  have h5a : SetFmlaProvable H₀ Γ (orTerm (notTerm A) (orTerm A (orTerm A B))) :=
    hBk_orLift_singleton_cut hpq hpr hqr hps hqs hrs (notTerm A) h4
      (hBk_rule23_erase hpq (SetFmlaDeriv.refl H₀ (Set.mem_singleton (orTerm (orTerm A B) A))))
  have h5 : SetFmlaProvable H₀ Γ (orTerm (notTerm A) (orTerm (orTerm A A) B)) :=
    hBk_orLift_singleton_cut hpq hpr hqr hps hqs hrs (notTerm A) h5a
      (hBk_rule21_erase hpq hpr hqr (SetFmlaDeriv.refl H₀ (Set.mem_singleton _)))
  have h5b : SetFmlaProvable H₀ Γ (orTerm (notTerm A) (orTerm B (orTerm A A))) :=
    hBk_orLift_singleton_cut hpq hpr hqr hps hqs hrs (notTerm A) h5
      (hBk_rule23_erase hpq (SetFmlaDeriv.refl H₀ (Set.mem_singleton _)))
  have h6a : SetFmlaProvable H₀ Γ (orTerm (orTerm (notTerm A) B) (orTerm A A)) :=
    hBk_rule21_erase hpq hpr hqr h5b
  have h6b : SetFmlaProvable H₀ Γ (orTerm (orTerm (notTerm A) B) A) :=
    hBk_orLift_singleton_cut hpq hpr hqr hps hqs hrs (orTerm (notTerm A) B) h6a (by
      simpa only [subst_orTerm, subst_var_eq] using
        hBk_apply_rule1
          (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule22 p)
            (by rw [hBkNon1StarBase_def]; tauto))
          (hBkRule22_eq p) (fun _ ↦ A) (by
            simpa only [subst_orTerm, subst_var_eq] using
              SetFmlaDeriv.refl H₀ (Set.mem_singleton (orTerm A A))))
  have h6c : SetFmlaProvable H₀ Γ (orTerm (notTerm A) (orTerm B A)) :=
    hBk_derive_rule27 hpq hpr hqr h6b
  have h6 : SetFmlaProvable H₀ Γ (orTerm (notTerm A) (orTerm A B)) :=
    hBk_orLift_singleton_cut hpq hpr hqr hps hqs hrs (notTerm A) h6c
      (hBk_rule23_erase hpq (SetFmlaDeriv.refl H₀ (Set.mem_singleton (orTerm B A))))
  rw [impTerm_eq]
  exact h6

/-- **Derived Rule $\mathbf{BK}_{28}$** (`bk.tex`, `prop:basic_deriv_rules_bk`):
$\{A \to C, B \to C\} / (A \lor B) \to C$, derivable without $\mathbf{BK}_{1\star}$. -/
theorem hBk_derive_rule28 {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B C : sigInfec.Term P}
    (hAC : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (impTerm A C))
    (hBC : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (impTerm B C)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (impTerm (orTerm A B) C) := by
  classical
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  rw [impTerm_eq] at hAC hBC ⊢
  let σ : P → sigInfec.Term P := fun x ↦ if x = p then A else B
  have hσp : σ p = A := by simp only [σ, ↓reduceIte]
  have hσq : σ q = B := by simp only [σ, hpq.symm, ↓reduceIte]
  have h12base : SetFmlaProvable H₀ {notTerm A, notTerm B} (notTerm (orTerm A B)) := by
    simpa only [subst_notTerm, subst_orTerm, subst_var_eq, hσp, hσq] using
      hBk_apply_rule2
        (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule12 p q)
          (by rw [hBkNon1StarBase_def]; tauto))
        (hBkRule12_eq p q) σ
        (by simpa only [subst_notTerm, subst_var_eq, hσp] using
          SetFmlaDeriv.refl H₀ (Set.mem_insert (notTerm A) {notTerm B}))
        (by simpa only [subst_notTerm, subst_var_eq, hσq] using
          SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_singleton (notTerm B))))
  exact hBk_rule23_erase hpq
    (hBk_orLift_pair_cut hpq hpr hqr hps hqs hrs C
      (hBk_rule23_erase hpq hAC) (hBk_rule23_erase hpq hBC) h12base)

private lemma hBk_dedthe_left_without_oneStar {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B C : sigInfec.Term P}
    (hd : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (insert A (insert (orTerm A B) Γ)) C) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (insert (orTerm A B) Γ) (impTerm A C) := by
  classical
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  have horLift := hBk_orLift_formula_without_oneStar hpq hpr hqr hps hqs hrs (notTerm A) hd
  rw [← impTerm_eq A C] at horLift
  refine SetFmlaDeriv.cut horLift ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hAB : SetFmlaProvable H₀ (insert (orTerm A B) Γ) (orTerm A B) :=
    SetFmlaDeriv.refl H₀ (Set.mem_insert _ _)
  rcases Set.mem_insert_iff.mp hγ with hγA | hγ'
  · rw [hγA]
    let σ : P → sigInfec.Term P := fun x ↦ if x = p then A else B
    have hσp : σ p = A := by simp only [σ, ↓reduceIte]
    have hσq : σ q = B := by simp only [σ, hpq.symm, ↓reduceIte]
    have h15 : SetFmlaProvable H₀ (insert (orTerm A B) Γ) (orTerm A (notTerm A)) := by
      simpa only [subst_orTerm, subst_notTerm, subst_var_eq, hσp] using
        hBk_apply_rule1
          (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule15Star p q)
            (by rw [hBkNon1StarBase_def]; tauto))
          (hBkRule15Star_eq p q) σ (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hAB)
    exact hBk_rule23_erase hpq h15
  · rcases Set.mem_insert_iff.mp hγ' with hγAB | hγΓ
    · rw [hγAB]
      exact hBk_derive_rule25 hpq hpr hqr hps hqs hrs hAB
    · let σ : P → sigInfec.Term P := fun x ↦ if x = p then A else if x = q then B else γ
      have hσp : σ p = A := by simp only [σ, ↓reduceIte]
      have hσq : σ q = B := by simp only [σ, hpq.symm, ↓reduceIte]
      have hσr : σ r = γ := by simp only [σ, hpr.symm, hqr.symm, ↓reduceIte]
      simpa only [subst_orTerm, subst_notTerm, subst_var_eq, hσp, hσr] using
        hBk_apply_rule2
          (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule24 p q r)
            (by rw [hBkNon1StarBase_def]; tauto))
          (hBkRule24_eq p q r) σ
          (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using hAB)
          (by simpa only [subst_var_eq, hσr] using
            SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ hγΓ))

/-- **Contextual Deduction Theorem Without $\mathbf{BK}_{1\star}$
(`prop:dedtheclassphi`, `bk.tex`)**: if `D ∈ {A, B}` and `Γ, A ∨ B, D ⊢ C` is provable in
`hBk p q r s` without using `hBkRule1Star p q`, then `Γ, A ∨ B ⊢ D → C` without using
`hBkRule1Star p q`. -/
theorem hBk_dedthe_without_oneStar {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B C D : sigInfec.Term P}
    (hD : D = A ∨ D = B)
    (hd : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (insert D (insert (orTerm A B) Γ)) C) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (insert (orTerm A B) Γ) (impTerm D C) := by
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  rcases hD with hDA | hDB
  · subst hDA
    exact hBk_dedthe_left_without_oneStar hpq hpr hqr hps hqs hrs hd
  · subst hDB
    have hswap1 : ∀ φ ∈ insert D (insert (orTerm A D) Γ),
        SetFmlaProvable H₀ (insert D (insert (orTerm D A) Γ)) φ := by
      intro φ hφ
      rcases Set.mem_insert_iff.mp hφ with hφD | hφ'
      · rw [hφD]
        exact SetFmlaDeriv.refl H₀ (Set.mem_insert _ _)
      · rcases Set.mem_insert_iff.mp hφ' with hφAD | hφΓ
        · rw [hφAD]
          exact hBk_rule23_erase hpq
            (SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hφΓ))
    have hd_swap : SetFmlaProvable H₀ (insert D (insert (orTerm D A) Γ)) C :=
      SetFmlaDeriv.cut hd hswap1
    have himp := hBk_dedthe_left_without_oneStar hpq hpr hqr hps hqs hrs hd_swap
    refine SetFmlaDeriv.cut himp fun φ hφ ↦ ?_
    rcases Set.mem_insert_iff.mp hφ with hφDA | hφΓ
    · rw [hφDA]
      exact hBk_rule23_erase hpq (SetFmlaDeriv.refl H₀ (Set.mem_insert _ _))
    · exact SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ hφΓ)

/-- Linear sequence version of `prop:dedtheclassphi` (`bk.tex`): if a valid linear sequence proof
`seq` in `hBk p q r s` witnesses `Γ, A ∨ B, D ⊢ C` without ever applying `hBkRule1Star p q`,
then `Γ, A ∨ B ⊢ D → C` without applying `hBkRule1Star p q`. -/
theorem hBk_dedthe_seq_without_oneStar {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B C D : sigInfec.Term P}
    (hD : D = A ∨ D = B) (seq : List (SetFmlaStep sigInfec P))
    (hvalid : SetFmlaSeqValid (hBk p q r s) (insert D (insert (orTerm A B) Γ)) seq)
    (hnouse : ∀ st ∈ seq, ¬ st.UsesRule (hBkRule1Star p q))
    (hC : ∃ st ∈ seq, st.formula = C) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (insert (orTerm A B) Γ) (impTerm D C) := by
  have hvalid0 := hvalid.erase_of_not_usesRule hnouse
  rcases hC with ⟨st, hst, rfl⟩
  obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp hst
  have hd : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      (insert D (insert (orTerm A B) Γ)) st.formula := by
    simpa only [his] using setFmlaSeqValid_to_provable hvalid0 i hi
  exact hBk_dedthe_without_oneStar hpq hpr hqr hps hqs hrs hD hd

end BkLiftingAndPropDeduction

end WeakKleene
