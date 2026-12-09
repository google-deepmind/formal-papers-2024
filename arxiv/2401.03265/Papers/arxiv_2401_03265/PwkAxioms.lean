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
public import Papers.arxiv_2401_03265.PwkSetSet

/-!
# Finite Single-Conclusion Hilbert System $\mathcal{H}_{\mathbf{PWK}}$

Formalization of the second half of Section 4 (`pwk.tex`) of Vitor Greati, Sérgio Marcelino, and
Umberto Rivieccio, *Finite Hilbert systems for Weak Kleene logics* (`arXiv:2401.03265`): the
Shoesmith–Smiley disjunction-lifting theorem (`setfmla_from_setset`), verification of `(disj)` for
$\mathbf{PWK}$ (`pwk_hasDisjProp`), and the finite 23-schema $\textsc{Set-Fmla}$ calculus
$\mathcal{H}_{\mathbf{PWK}}$ (`hPwk_setFmlaProvable_eq_pwkMat`).

## Main declarations

- `WeakKleene.setfmla_from_setset`, `WeakKleene.pwk_hasDisjProp`.
- `WeakKleene.hPwkRule1`, ..., `WeakKleene.hPwkRule23`, `WeakKleene.hPwk`,
  `WeakKleene.hPwk_schemas_def`, `WeakKleene.hPwk_isFinitary`, `WeakKleene.hPwk_finite_schemas`,
  `WeakKleene.hPwk_soundForMatrix`, `WeakKleene.hPwk_sound`,
  `WeakKleene.hPwk_setFmlaProvable_eq_pwkMat`.

## Source correspondence

- `pwk.tex` (`arXiv:2401.03265`):
  - Theorem `\label{fact:setfmla-from-setset}`.
  - Definition of $\mathcal{H}_{\mathbf{PWK}}$ (`\mathbf{PWK}_1`–`\mathbf{PWK}_{23}`).
  - Proposition `\label{fact:pwk-satisf-disj}`.
  - Theorem establishing $\vdash_{\mathcal{H}_{\mathbf{PWK}}} = \vdash_{\mathbf{PWK}}$.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

/-! ### Shoesmith–Smiley Disjunction Conversion and $\mathcal{H}_{\mathbf{PWK}}$ (`pwk.tex`) -/

section PwkSetFmla

variable {P : Type*}

/-- **Shoesmith–Smiley $\textsc{Set-Set}$ to $\textsc{Set-Fmla}$ Conversion**
(`pwk.tex`, `fact:setfmla-from-setset`):
if `R` is a finitary $\textsc{Set-Set}$ calculus axiomatizing `Rrel`, variable `p₀` does not occur
in any schema of `R`, `p₁, p₂, p₃` are pairwise distinct, and `setSetCompanion Rrel` satisfies
`(disj)` for `C`, then `R.disjLift C p₀ p₁ p₂ p₃` axiomatizes `setSetCompanion Rrel`. -/
theorem setfmla_from_setset {L : Language.{0, 0}} {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {Rrel : SetSetRelation L P} (hRel : SetSetProvable R = Rrel)
    {C : L.Term (Fin 2)} {p₀ p₁ p₂ p₃ : P}
    (hp₀ : ∀ r ∈ R.schemas, ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hdisj : HasDisjProp C (setSetCompanion Rrel)) :
    SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) = setSetCompanion Rrel :=
  setFmlaProvable_disjLift_eq_companion hfin hRel hp₀ h12 h13 h23 hdisj

/-- **Disjunction Property for $\mathbf{PWK}$** (`pwk.tex`, `fact:pwk-satisf-disj`):
$\Phi, \varphi \vdash_{\mathbf{PWK}} \gamma$ and $\Phi, \psi \vdash_{\mathbf{PWK}} \gamma$ iff
$\Phi, \varphi \lor \psi \vdash_{\mathbf{PWK}} \gamma$. -/
theorem pwk_hasDisjProp : HasDisjProp orBinSchema (pwkMat.setFmlaRel P) := by
  intro Γ φ ψ γ
  rw [orBinSchema_applyBin, LogicalMatrix.setFmlaRel_iff, LogicalMatrix.setFmlaRel_iff,
    LogicalMatrix.setFmlaRel_iff]
  constructor
  · rintro ⟨h1, h2⟩ v hv
    have hor := hv (orTerm φ ψ) (Set.mem_insert _ _)
    rw [realize_orTerm_wk, pwk_orTerm_designated_iff] at hor
    rcases hor with hφ | hψ
    · refine h1 v fun ξ hξ ↦ ?_
      rcases Set.mem_insert_iff.mp hξ with rfl | hξΓ
      · exact hφ
      · exact hv ξ (Set.mem_insert_of_mem _ hξΓ)
    · refine h2 v fun ξ hξ ↦ ?_
      rcases Set.mem_insert_iff.mp hξ with rfl | hξΓ
      · exact hψ
      · exact hv ξ (Set.mem_insert_of_mem _ hξΓ)
  · intro h
    constructor
    · intro v hv
      refine h v fun ξ hξ ↦ ?_
      rcases Set.mem_insert_iff.mp hξ with rfl | hξΓ
      · rw [realize_orTerm_wk, pwk_orTerm_designated_iff]
        exact Or.inl (hv φ (Set.mem_insert _ _))
      · exact hv ξ (Set.mem_insert_of_mem _ hξΓ)
    · intro v hv
      refine h v fun ξ hξ ↦ ?_
      rcases Set.mem_insert_iff.mp hξ with rfl | hξΓ
      · rw [realize_orTerm_wk, pwk_orTerm_designated_iff]
        exact Or.inr (hv ψ (Set.mem_insert _ _))
      · exact hv ξ (Set.mem_insert_of_mem _ hξΓ)

/-- Rule $\mathbf{PWK}_1$: $\varnothing / p \lor \neg p$. -/
def hPwkRule1 (p : P) : SetFmlaRule sigInfec P where
  premises := ∅
  conclusion := orTerm (Term.var p) (notTerm (Term.var p))

/-- Rule $\mathbf{PWK}_2$: $\{p \lor r\} / \neg\neg p \lor r$. -/
def hPwkRule2 (p r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var r)}
  conclusion := orTerm (notTerm (notTerm (Term.var p))) (Term.var r)

/-- Rule $\mathbf{PWK}_3$: $\{\neg\neg p \lor r\} / p \lor r$. -/
def hPwkRule3 (p r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (notTerm (notTerm (Term.var p))) (Term.var r)}
  conclusion := orTerm (Term.var p) (Term.var r)

/-- Rule $\mathbf{PWK}_4$: $\{p \lor r, q \lor r\} / (p \land q) \lor r$. -/
def hPwkRule4 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var r), orTerm (Term.var q) (Term.var r)}
  conclusion := orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_5$: $\{(p \land q) \lor r\} / (p \lor q) \lor r$. -/
def hPwkRule5 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)}
  conclusion := orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_6$: $\{(p \land q) \lor r\} / (p \lor \neg q) \lor r$. -/
def hPwkRule6 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)}
  conclusion := orTerm (orTerm (Term.var p) (notTerm (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_7$: $\{(p \land q) \lor r\} / (\neg p \lor q) \lor r$. -/
def hPwkRule7 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)}
  conclusion := orTerm (orTerm (notTerm (Term.var p)) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_8$: $\{\neg(p \land q) \lor r\} / (\neg p \lor \neg q) \lor r$. -/
def hPwkRule8 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (notTerm (andTerm (Term.var p) (Term.var q))) (Term.var r)}
  conclusion := orTerm (orTerm (notTerm (Term.var p)) (notTerm (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_9$: $\{p \lor r, \neg p \lor r\} / (p \land q) \lor r$. -/
def hPwkRule9 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var r), orTerm (notTerm (Term.var p)) (Term.var r)}
  conclusion := orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_{10}$: $\{\neg p \lor r\} / \neg(p \land q) \lor r$. -/
def hPwkRule10 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (notTerm (Term.var p)) (Term.var r)}
  conclusion := orTerm (notTerm (andTerm (Term.var p) (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_{11}$: $\{q \lor r, \neg q \lor r\} / (p \land q) \lor r$. -/
def hPwkRule11 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var q) (Term.var r), orTerm (notTerm (Term.var q)) (Term.var r)}
  conclusion := orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_{12}$: $\{\neg q \lor r\} / \neg(p \land q) \lor r$. -/
def hPwkRule12 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (notTerm (Term.var q)) (Term.var r)}
  conclusion := orTerm (notTerm (andTerm (Term.var p) (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_{13}$: $\{p \lor r\} / (p \lor q) \lor r$. -/
def hPwkRule13 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var r)}
  conclusion := orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_{14}$: $\{q \lor r\} / (p \lor q) \lor r$. -/
def hPwkRule14 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var q) (Term.var r)}
  conclusion := orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_{15}$: $\{\neg(p \lor q) \lor r\} / (p \lor \neg q) \lor r$. -/
def hPwkRule15 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)}
  conclusion := orTerm (orTerm (Term.var p) (notTerm (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_{16}$: $\{\neg(p \lor q) \lor r\} / (\neg p \lor q) \lor r$. -/
def hPwkRule16 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)}
  conclusion := orTerm (orTerm (notTerm (Term.var p)) (Term.var q)) (Term.var r)

/-- Rule $\mathbf{PWK}_{17}$: $\{\neg(p \lor q) \lor r\} / (\neg p \lor \neg q) \lor r$. -/
def hPwkRule17 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)}
  conclusion := orTerm (orTerm (notTerm (Term.var p)) (notTerm (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_{18}$: $\{p \lor r, \neg p \lor r\} / \neg(p \lor q) \lor r$. -/
def hPwkRule18 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var p) (Term.var r), orTerm (notTerm (Term.var p)) (Term.var r)}
  conclusion := orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_{19}$: $\{q \lor r, \neg q \lor r\} / \neg(p \lor q) \lor r$. -/
def hPwkRule19 (p q r : P) : SetFmlaRule sigInfec P where
  premises := {orTerm (Term.var q) (Term.var r), orTerm (notTerm (Term.var q)) (Term.var r)}
  conclusion := orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)

/-- Rule $\mathbf{PWK}_{20}$: $\{p \lor p\} / p$. -/
def hPwkRule20 (p : P) : SetFmlaRule sigInfec P :=
  disjIdemRule orBinSchema p

/-- Rule $\mathbf{PWK}_{21}$: $\{p\} / p \lor q$. -/
def hPwkRule21 (p q : P) : SetFmlaRule sigInfec P :=
  disjWknRule orBinSchema p q

/-- Rule $\mathbf{PWK}_{22}$: $\{p \lor q\} / q \lor p$. -/
def hPwkRule22 (p q : P) : SetFmlaRule sigInfec P :=
  disjCommRule orBinSchema p q

/-- Rule $\mathbf{PWK}_{23}$: $\{p \lor (q \lor r)\} / (p \lor q) \lor r$. -/
def hPwkRule23 (p q r : P) : SetFmlaRule sigInfec P :=
  disjAssocRule orBinSchema p q r

@[simp]
theorem hPwkRule1_eq (p : P) :
    hPwkRule1 p = ⟨∅, orTerm (Term.var p) (notTerm (Term.var p))⟩ := rfl

@[simp]
theorem hPwkRule2_eq (p r : P) :
    hPwkRule2 p r =
      ⟨{orTerm (Term.var p) (Term.var r)},
        orTerm (notTerm (notTerm (Term.var p))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule3_eq (p r : P) :
    hPwkRule3 p r =
      ⟨{orTerm (notTerm (notTerm (Term.var p))) (Term.var r)},
        orTerm (Term.var p) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule4_eq (p q r : P) :
    hPwkRule4 p q r =
      ⟨{orTerm (Term.var p) (Term.var r), orTerm (Term.var q) (Term.var r)},
        orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule5_eq (p q r : P) :
    hPwkRule5 p q r =
      ⟨{orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)},
        orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule6_eq (p q r : P) :
    hPwkRule6 p q r =
      ⟨{orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)},
        orTerm (orTerm (Term.var p) (notTerm (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule7_eq (p q r : P) :
    hPwkRule7 p q r =
      ⟨{orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)},
        orTerm (orTerm (notTerm (Term.var p)) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule8_eq (p q r : P) :
    hPwkRule8 p q r =
      ⟨{orTerm (notTerm (andTerm (Term.var p) (Term.var q))) (Term.var r)},
        orTerm (orTerm (notTerm (Term.var p)) (notTerm (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule9_eq (p q r : P) :
    hPwkRule9 p q r =
      ⟨{orTerm (Term.var p) (Term.var r), orTerm (notTerm (Term.var p)) (Term.var r)},
        orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule10_eq (p q r : P) :
    hPwkRule10 p q r =
      ⟨{orTerm (notTerm (Term.var p)) (Term.var r)},
        orTerm (notTerm (andTerm (Term.var p) (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule11_eq (p q r : P) :
    hPwkRule11 p q r =
      ⟨{orTerm (Term.var q) (Term.var r), orTerm (notTerm (Term.var q)) (Term.var r)},
        orTerm (andTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule12_eq (p q r : P) :
    hPwkRule12 p q r =
      ⟨{orTerm (notTerm (Term.var q)) (Term.var r)},
        orTerm (notTerm (andTerm (Term.var p) (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule13_eq (p q r : P) :
    hPwkRule13 p q r =
      ⟨{orTerm (Term.var p) (Term.var r)},
        orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule14_eq (p q r : P) :
    hPwkRule14 p q r =
      ⟨{orTerm (Term.var q) (Term.var r)},
        orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule15_eq (p q r : P) :
    hPwkRule15 p q r =
      ⟨{orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)},
        orTerm (orTerm (Term.var p) (notTerm (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule16_eq (p q r : P) :
    hPwkRule16 p q r =
      ⟨{orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)},
        orTerm (orTerm (notTerm (Term.var p)) (Term.var q)) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule17_eq (p q r : P) :
    hPwkRule17 p q r =
      ⟨{orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)},
        orTerm (orTerm (notTerm (Term.var p)) (notTerm (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule18_eq (p q r : P) :
    hPwkRule18 p q r =
      ⟨{orTerm (Term.var p) (Term.var r), orTerm (notTerm (Term.var p)) (Term.var r)},
        orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule19_eq (p q r : P) :
    hPwkRule19 p q r =
      ⟨{orTerm (Term.var q) (Term.var r), orTerm (notTerm (Term.var q)) (Term.var r)},
        orTerm (notTerm (orTerm (Term.var p) (Term.var q))) (Term.var r)⟩ := rfl

@[simp]
theorem hPwkRule20_eq (p : P) :
    hPwkRule20 p = ⟨{orTerm (Term.var p) (Term.var p)}, Term.var p⟩ := by
  have h : hPwkRule20 p = ⟨{orBinSchema.applyBin (Term.var p) (Term.var p)}, Term.var p⟩ := rfl
  simpa only [orBinSchema_applyBin] using h

@[simp]
theorem hPwkRule21_eq (p q : P) :
    hPwkRule21 p q = ⟨{Term.var p}, orTerm (Term.var p) (Term.var q)⟩ := by
  have h : hPwkRule21 p q = ⟨{Term.var p}, orBinSchema.applyBin (Term.var p) (Term.var q)⟩ := rfl
  simpa only [orBinSchema_applyBin] using h

@[simp]
theorem hPwkRule22_eq (p q : P) :
    hPwkRule22 p q =
      ⟨{orTerm (Term.var p) (Term.var q)}, orTerm (Term.var q) (Term.var p)⟩ := by
  have h : hPwkRule22 p q =
      ⟨{orBinSchema.applyBin (Term.var p) (Term.var q)},
        orBinSchema.applyBin (Term.var q) (Term.var p)⟩ := rfl
  simpa only [orBinSchema_applyBin] using h

@[simp]
theorem hPwkRule23_eq (p q r : P) :
    hPwkRule23 p q r =
      ⟨{orTerm (Term.var p) (orTerm (Term.var q) (Term.var r))},
        orTerm (orTerm (Term.var p) (Term.var q)) (Term.var r)⟩ := by
  have h : hPwkRule23 p q r =
      ⟨{orBinSchema.applyBin (Term.var p) (orBinSchema.applyBin (Term.var q) (Term.var r))},
        orBinSchema.applyBin (orBinSchema.applyBin (Term.var p) (Term.var q)) (Term.var r)⟩ := rfl
  simpa only [orBinSchema_applyBin] using h

/-- The 23-schema $\textsc{Set-Fmla}$ Hilbert calculus $\mathcal{H}_{\mathbf{PWK}}$
(`pwk.tex`, Definition of $\mathcal{H}_{\mathbf{PWK}}$). -/
def hPwk (p q r : P) : SetFmlaCalculus sigInfec P where
  schemas :=
    {hPwkRule1 p, hPwkRule2 p r, hPwkRule3 p r, hPwkRule4 p q r, hPwkRule5 p q r,
      hPwkRule6 p q r, hPwkRule7 p q r, hPwkRule8 p q r, hPwkRule9 p q r, hPwkRule10 p q r,
      hPwkRule11 p q r, hPwkRule12 p q r, hPwkRule13 p q r, hPwkRule14 p q r, hPwkRule15 p q r,
      hPwkRule16 p q r, hPwkRule17 p q r, hPwkRule18 p q r, hPwkRule19 p q r, hPwkRule20 p,
      hPwkRule21 p q, hPwkRule22 p q, hPwkRule23 p q r}

/-- Definitional characterization of the rule schemas of `hPwk p q r`. -/
theorem hPwk_schemas_def (p q r : P) :
    (hPwk p q r).schemas =
      {hPwkRule1 p, hPwkRule2 p r, hPwkRule3 p r, hPwkRule4 p q r, hPwkRule5 p q r,
        hPwkRule6 p q r, hPwkRule7 p q r, hPwkRule8 p q r, hPwkRule9 p q r, hPwkRule10 p q r,
        hPwkRule11 p q r, hPwkRule12 p q r, hPwkRule13 p q r, hPwkRule14 p q r, hPwkRule15 p q r,
        hPwkRule16 p q r, hPwkRule17 p q r, hPwkRule18 p q r, hPwkRule19 p q r, hPwkRule20 p,
        hPwkRule21 p q, hPwkRule22 p q, hPwkRule23 p q r} := rfl

/-- `hPwk p q r` has finite premise sets (`IsFinitary`). -/
theorem hPwk_isFinitary (p q r : P) : (hPwk p q r).IsFinitary := by
  rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact Set.finite_empty
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact (Set.finite_singleton _).insert _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact (Set.finite_singleton _).insert _
  · exact Set.finite_singleton _
  · exact (Set.finite_singleton _).insert _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact (Set.finite_singleton _).insert _
  · exact (Set.finite_singleton _).insert _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _

/-- `hPwk p q r` is presented by finitely many rule schemas. -/
theorem hPwk_finite_schemas (p q r : P) : (hPwk p q r).schemas.Finite := by
  rw [hPwk_schemas_def]
  exact ((((((((((((((((((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _

private lemma disj_structural_pair_right_equiv {H : SetFmlaCalculus sigInfec P}
    {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsub : disjStructuralSchemas orBinSchema p q r ⊆ H.schemas)
    (a b Z : sigInfec.Term P) (s : Set (sigInfec.Term P)) (hs : s.Finite) (hne : s.Nonempty)
    (heq : ∀ φ, φ ∈ s ↔ φ = a ∨ φ = b) :
    SetFmlaProvable H {orTerm (orTerm a b) Z}
        (orTerm (Term.disjFin orBinSchema s hs hne) Z) ∧
      SetFmlaProvable H {orTerm (Term.disjFin orBinSchema s hs hne) Z}
        (orTerm (orTerm a b) Z) := by
  let R₀ : SetSetCalculus sigInfec P := ⟨∅⟩
  have hfin0 : R₀.IsFinitary := fun _ h ↦ False.elim (Set.notMem_empty _ h)
  have hfresh0 : ∀ x ∈ R₀.schemas, ∀ φ ∈ x.premises ∪ x.conclusions, p ∉ φ.vars :=
    fun _ h ↦ False.elim (Set.notMem_empty _ h)
  let H₀ := R₀.disjLift orBinSchema p p q r
  have hdisj0 : HasDisjProp orBinSchema (SetFmlaProvable H₀) :=
    SetSetCalculus.hasDisjProp_disjLift hfin0 hfresh0 hpq hpr hqr
  have hsub0 : H₀.schemas ⊆ H.schemas := by
    intro s hs'
    rcases hs' with hs'' | ⟨x, hx, _⟩
    · exact hsub hs''
    · exact False.elim (Set.notMem_empty _ hx)
  have hsub0_self : disjStructuralSchemas orBinSchema p q r ⊆ H₀.schemas := Set.subset_union_left
  obtain ⟨hd, tl, heqv, hdl⟩ := Term.exists_disjList1_of_disjFin orBinSchema s hs hne
  have hfold : ∀ (x : sigInfec.Term P) (l : List (sigInfec.Term P)),
      orTerm (Term.disjList1 orBinSchema x l) Z =
        Term.disjList1 orBinSchema x (l ++ [Z]) := by
    intro x l
    induction l generalizing x with
    | nil =>
      simp only [Term.disjList1_nil, List.nil_append, Term.disjList1_cons, orBinSchema_applyBin]
    | cons y l' ih =>
      simp only [Term.disjList1_cons, List.cons_append, ih]
  have h1 : orTerm (Term.disjFin orBinSchema s hs hne) Z =
      Term.disjList1 orBinSchema hd (tl ++ [Z]) := by
    rw [hdl, hfold]
  have h2 : orTerm (orTerm a b) Z = Term.disjList1 orBinSchema a [b, Z] := by
    simp only [Term.disjList1_cons, Term.disjList1_nil, orBinSchema_applyBin]
  have heqv' : ∀ φ, φ ∈ a :: [b, Z] ↔ φ ∈ hd :: (tl ++ [Z]) := by
    intro φ
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    have hmem : φ ∈ hd :: tl ↔ φ = a ∨ φ = b := by rw [heqv, heq]
    simp only [List.mem_cons] at hmem
    tauto
  rw [h1, h2]
  constructor
  · exact SetFmlaDeriv.mono_calculus hsub0
      (disj_disjList1_equiv hpq hsub0_self hdisj0 heqv')
  · exact SetFmlaDeriv.mono_calculus hsub0
      (disj_disjList1_equiv hpq hsub0_self hdisj0 fun φ ↦ (heqv' φ).symm)

private lemma hPwk_derive_disjLift_rPwk {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ s ∈ ((rPwk p q).disjLift orBinSchema r p q r).schemas,
      SetFmlaProvable (hPwk p q r) s.premises s.conclusion := by
  classical
  let H := hPwk p q r
  have hsub : disjStructuralSchemas orBinSchema p q r ⊆ H.schemas := by
    rintro x (rfl | rfl | rfl | rfl) <;> rw [hPwk_schemas_def] <;> tauto
  have hfin := rPwk_isFinitary p q
  have hdisjLift_sing : ∀ {rp : SetSetRule sigInfec P} {δ : sigInfec.Term P}
      (hrp : rp ∈ (rPwk p q).schemas) (hnot : ¬ (rp.premises = ∅ ∧ ∃ χ, rp.conclusions = {χ}))
      (hconc : rp.conclusions = {δ})
      (hd : SetFmlaProvable H ((fun γ ↦ orTerm γ (Term.var r)) '' rp.premises)
        (orTerm δ (Term.var r))),
      SetFmlaProvable H (rp.disjLift orBinSchema r).premises
        (rp.disjLift orBinSchema r).conclusion := by
    intro rp δ hrp hnot hconc hd
    have hcrfin : rp.conclusions.Finite := (hfin rp hrp).2
    have hcrne : rp.conclusions.Nonempty := by rw [hconc]; exact Set.singleton_nonempty δ
    rw [SetSetRule.disjLift_of_nonempty orBinSchema r hnot hcrfin hcrne]
    simp only [orBinSchema_applyBin] at hd ⊢
    have hpair := disj_structural_pair_right_equiv hpq hpr hqr hsub δ δ (Term.var r)
      rp.conclusions hcrfin hcrne (fun φ ↦ by rw [hconc, Set.mem_singleton_iff]; tauto)
    have hidem : SetFmlaProvable H {orTerm δ (Term.var r)}
        (orTerm (orTerm δ δ) (Term.var r)) := by
      have hw := disj_wknOrRight hpq hpr hqr hsub δ
        (SetFmlaDeriv.refl H (Set.mem_singleton (orBinSchema.applyBin δ (Term.var r))))
      simpa only [orBinSchema_applyBin] using hw
    exact SetFmlaDeriv.cut_one
      (SetFmlaDeriv.cut_one hd
        (SetFmlaDeriv.mono hidem (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
      (SetFmlaDeriv.mono hpair.1 (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  have hdisjLift_pair : ∀ {rp : SetSetRule sigInfec P} {a b : sigInfec.Term P}
      (hrp : rp ∈ (rPwk p q).schemas) (hnot : ¬ (rp.premises = ∅ ∧ ∃ χ, rp.conclusions = {χ}))
      (hconc : rp.conclusions = {a, b})
      (hd : SetFmlaProvable H ((fun γ ↦ orTerm γ (Term.var r)) '' rp.premises)
        (orTerm (orTerm a b) (Term.var r))),
      SetFmlaProvable H (rp.disjLift orBinSchema r).premises
        (rp.disjLift orBinSchema r).conclusion := by
    intro rp a b hrp hnot hconc hd
    have hcrfin : rp.conclusions.Finite := (hfin rp hrp).2
    have hcrne : rp.conclusions.Nonempty := by rw [hconc]; exact Set.insert_nonempty _ _
    rw [SetSetRule.disjLift_of_nonempty orBinSchema r hnot hcrfin hcrne]
    simp only [orBinSchema_applyBin] at hd ⊢
    have hpair := disj_structural_pair_right_equiv hpq hpr hqr hsub a b (Term.var r)
      rp.conclusions hcrfin hcrne
      (fun φ ↦ by rw [hconc, Set.mem_insert_iff, Set.mem_singleton_iff])
    exact SetFmlaDeriv.cut_one hd
      (SetFmlaDeriv.mono hpair.1 (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  have hnot_sing : ∀ {a b : sigInfec.Term P},
      ¬ (({a} : Set (sigInfec.Term P)) = ∅ ∧ ∃ χ, ({b} : Set (sigInfec.Term P)) = {χ}) :=
    fun h ↦ Set.notMem_empty _ (h.1 ▸ Set.mem_singleton _)
  have hnot_pair_pre : ∀ {a₁ a₂ b : sigInfec.Term P},
      ¬ (({a₁, a₂} : Set (sigInfec.Term P)) = ∅ ∧
        ∃ χ, ({b} : Set (sigInfec.Term P)) = {χ}) :=
    fun h ↦ Set.notMem_empty _ (h.1 ▸ Set.mem_insert _ _)
  have hnot_pair_conc : ∀ {a b₁ b₂ : sigInfec.Term P},
      ¬ (({a} : Set (sigInfec.Term P)) = ∅ ∧
        ∃ χ, ({b₁, b₂} : Set (sigInfec.Term P)) = {χ}) :=
    fun h ↦ Set.notMem_empty _ (h.1 ▸ Set.mem_singleton _)
  rintro s (hs_struct | ⟨rp, hrp, rfl⟩)
  · exact SetFmlaDeriv.rule_base (hsub hs_struct) fun _ h ↦ SetFmlaDeriv.refl H h
  · rw [rPwk_schemas_def] at hrp
    have hmem_base : ∀ rp₀, rp₀ = rPwkRule1 p ∨ rp₀ = rPwkRule2 p ∨ rp₀ = rPwkRule3 p ∨
        rp₀ = rPwkRule4 p q ∨ rp₀ = rPwkRule5 p q ∨ rp₀ = rPwkRule6 p q ∨ rp₀ = rPwkRule7 p q ∨
        rp₀ = rPwkRule8 p q ∨ rp₀ = rPwkRule9 p q ∨ rp₀ = rPwkRule10 p q ∨
        rp₀ = rPwkRule11 p q ∨ rp₀ = rPwkRule12 p q ∨ rp₀ = rPwkRule13 p q ∨
        rp₀ = rPwkRule14 p q ∨ rp₀ = rPwkRule15 p q ∨ rp₀ = rPwkRule16 p q ∨
        rp₀ = rPwkRule17 p q ∨ rp₀ = rPwkRule18 p q ∨ rp₀ = rPwkRule19 p q ∨
        rp₀ = rPwkRule20 p q → rp₀ ∈ (rPwk p q).schemas := fun _ h ↦ by
      rw [rPwk_schemas_def]
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
    have hsing_prem : ∀ {c b : sigInfec.Term P},
        (⟨{orTerm c (Term.var r)}, b⟩ : SetFmlaRule sigInfec P) ∈ H.schemas →
          SetFmlaProvable H ((fun γ ↦ orTerm γ (Term.var r)) '' {c}) b := fun hr ↦
      SetFmlaDeriv.rule_base hr fun γ hγ ↦ by
        rw [Set.mem_singleton_iff] at hγ
        subst hγ
        exact SetFmlaDeriv.refl H ⟨_, Set.mem_singleton _, rfl⟩
    have hpair_prem : ∀ {c₁ c₂ b : sigInfec.Term P},
        (⟨{orTerm c₁ (Term.var r), orTerm c₂ (Term.var r)}, b⟩ : SetFmlaRule sigInfec P) ∈
          H.schemas →
          SetFmlaProvable H ((fun γ ↦ orTerm γ (Term.var r)) '' {c₁, c₂}) b := fun hr ↦
      SetFmlaDeriv.rule_base hr fun γ hγ ↦ by
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · exact SetFmlaDeriv.refl H ⟨_, Set.mem_insert _ _, rfl⟩
        · rw [Set.mem_singleton_iff] at hγ'
          subst hγ'
          exact SetFmlaDeriv.refl H ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
    rcases hrp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : (rPwkRule1 p).conclusions.Nonempty := by
        rw [rPwkRule1_eq]
        exact Set.insert_nonempty _ _
      have hcrfin : (rPwkRule1 p).conclusions.Finite := (hfin _ (by
        rw [rPwk_schemas_def]; exact Set.mem_insert _ _)).2
      have hnot : ¬ ((rPwkRule1 p).premises = ∅ ∧
          ∃ χ, (rPwkRule1 p).conclusions = {χ}) := by
        rintro ⟨_, χ, hχ⟩
        rw [rPwkRule1_eq] at hχ
        have h1 : Term.var p ∈ ({χ} : Set (sigInfec.Term P)) := hχ ▸ Set.mem_insert _ _
        have h2 : notTerm (Term.var p) ∈ ({χ} : Set (sigInfec.Term P)) :=
          hχ ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
        rw [Set.mem_singleton_iff] at h1 h2
        exact absurd (h1.trans h2.symm) (var_ne_notTerm p (Term.var p))
      rw [SetSetRule.disjLift_of_nonempty orBinSchema r hnot hcrfin hne]
      simp only [rPwkRule1_eq, Set.image_empty, orBinSchema_applyBin]
      have hax : SetFmlaProvable H ∅ (orTerm (Term.var p) (notTerm (Term.var p))) :=
        SetFmlaDeriv.rule_base (r := hPwkRule1 p)
          (by rw [hPwk_schemas_def]; exact Set.mem_insert _ _)
          fun _ h ↦ False.elim (Set.notMem_empty _ h)
      have hpair := disj_structural_pair_right_equiv hpq hpr hqr hsub
        (Term.var p) (notTerm (Term.var p)) (Term.var r) (rPwkRule1 p).conclusions hcrfin hne
        (fun φ ↦ by simp only [rPwkRule1_eq, Set.mem_insert_iff, Set.mem_singleton_iff])
      have hwkn := disj_wkn hpq (hsub (Or.inr (Or.inl rfl))) (Term.var r) hax
      rw [orBinSchema_applyBin] at hwkn
      exact SetFmlaDeriv.cut_one hwkn
        (SetFmlaDeriv.mono hpair.1 (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    · refine hdisjLift_sing (hmem_base (rPwkRule2 p) (by tauto))
        (by rw [rPwkRule2_eq]; exact hnot_sing) (by rw [rPwkRule2_eq]) ?_
      rw [rPwkRule2_eq]
      refine hsing_prem ?_
      rw [← hPwkRule2_eq p r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule3 p) (by tauto))
        (by rw [rPwkRule3_eq]; exact hnot_sing) (by rw [rPwkRule3_eq]) ?_
      rw [rPwkRule3_eq]
      refine hsing_prem ?_
      rw [← hPwkRule3_eq p r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule4 p q) (by tauto))
        (by rw [rPwkRule4_eq]; exact hnot_pair_pre) (by rw [rPwkRule4_eq]) ?_
      rw [rPwkRule4_eq]
      refine hpair_prem ?_
      rw [← hPwkRule4_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_pair (hmem_base (rPwkRule5 p q) (by tauto))
        (by rw [rPwkRule5_eq]; exact hnot_pair_conc) (by rw [rPwkRule5_eq]) ?_
      rw [rPwkRule5_eq]
      refine hsing_prem ?_
      rw [← hPwkRule5_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_pair (hmem_base (rPwkRule6 p q) (by tauto))
        (by rw [rPwkRule6_eq]; exact hnot_pair_conc) (by rw [rPwkRule6_eq]) ?_
      rw [rPwkRule6_eq]
      refine hsing_prem ?_
      rw [← hPwkRule6_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_pair (hmem_base (rPwkRule7 p q) (by tauto))
        (by rw [rPwkRule7_eq]; exact hnot_pair_conc) (by rw [rPwkRule7_eq]) ?_
      rw [rPwkRule7_eq]
      refine hsing_prem ?_
      rw [← hPwkRule7_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_pair (hmem_base (rPwkRule8 p q) (by tauto))
        (by rw [rPwkRule8_eq]; exact hnot_pair_conc) (by rw [rPwkRule8_eq]) ?_
      rw [rPwkRule8_eq]
      refine hsing_prem ?_
      rw [← hPwkRule8_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule9 p q) (by tauto))
        (by rw [rPwkRule9_eq]; exact hnot_pair_pre) (by rw [rPwkRule9_eq]) ?_
      rw [rPwkRule9_eq]
      refine hpair_prem ?_
      rw [← hPwkRule9_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule10 p q) (by tauto))
        (by rw [rPwkRule10_eq]; exact hnot_sing) (by rw [rPwkRule10_eq]) ?_
      rw [rPwkRule10_eq]
      refine hsing_prem ?_
      rw [← hPwkRule10_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule11 p q) (by tauto))
        (by rw [rPwkRule11_eq]; exact hnot_pair_pre) (by rw [rPwkRule11_eq]) ?_
      rw [rPwkRule11_eq]
      refine hpair_prem ?_
      rw [← hPwkRule11_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule12 p q) (by tauto))
        (by rw [rPwkRule12_eq]; exact hnot_sing) (by rw [rPwkRule12_eq]) ?_
      rw [rPwkRule12_eq]
      refine hsing_prem ?_
      rw [← hPwkRule12_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule13 p q) (by tauto))
        (by rw [rPwkRule13_eq]; exact hnot_sing) (by rw [rPwkRule13_eq]) ?_
      rw [rPwkRule13_eq]
      refine hsing_prem ?_
      rw [← hPwkRule13_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule14 p q) (by tauto))
        (by rw [rPwkRule14_eq]; exact hnot_sing) (by rw [rPwkRule14_eq]) ?_
      rw [rPwkRule14_eq]
      refine hsing_prem ?_
      rw [← hPwkRule14_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_pair (hmem_base (rPwkRule15 p q) (by tauto))
        (by rw [rPwkRule15_eq]; exact hnot_pair_conc) (by rw [rPwkRule15_eq]) ?_
      rw [rPwkRule15_eq]
      exact SetFmlaDeriv.refl H ⟨_, Set.mem_singleton _, rfl⟩
    · refine hdisjLift_pair (hmem_base (rPwkRule16 p q) (by tauto))
        (by rw [rPwkRule16_eq]; exact hnot_pair_conc) (by rw [rPwkRule16_eq]) ?_
      rw [rPwkRule16_eq]
      refine hsing_prem ?_
      rw [← hPwkRule15_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_pair (hmem_base (rPwkRule17 p q) (by tauto))
        (by rw [rPwkRule17_eq]; exact hnot_pair_conc) (by rw [rPwkRule17_eq]) ?_
      rw [rPwkRule17_eq]
      refine hsing_prem ?_
      rw [← hPwkRule16_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_pair (hmem_base (rPwkRule18 p q) (by tauto))
        (by rw [rPwkRule18_eq]; exact hnot_pair_conc) (by rw [rPwkRule18_eq]) ?_
      rw [rPwkRule18_eq]
      refine hsing_prem ?_
      rw [← hPwkRule17_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule19 p q) (by tauto))
        (by rw [rPwkRule19_eq]; exact hnot_pair_pre) (by rw [rPwkRule19_eq]) ?_
      rw [rPwkRule19_eq]
      refine hpair_prem ?_
      rw [← hPwkRule18_eq p q r, hPwk_schemas_def]
      tauto
    · refine hdisjLift_sing (hmem_base (rPwkRule20 p q) (by tauto))
        (by rw [rPwkRule20_eq]; exact hnot_pair_pre) (by rw [rPwkRule20_eq]) ?_
      rw [rPwkRule20_eq]
      refine hpair_prem ?_
      rw [← hPwkRule19_eq p q r, hPwk_schemas_def]
      tauto

/-- `hPwk p q r` is sound for `pwkMat`. -/
theorem hPwk_soundForMatrix (p q r : P) : (hPwk p q r).SoundForMatrix pwkMat := by
  rw [SetFmlaCalculus.soundForMatrix_iff, hPwk_schemas_def]
  rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [LogicalMatrix.setFmlaRel_iff] <;> intro v hv
  · simp only [hPwkRule1_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff]
    cases v p <;> simp
  · have h1 := hv _ (Set.mem_singleton _)
    simpa only [hPwkRule2_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      WeakKleeneVal.not_not] using h1
  · have h1 := hv _ (Set.mem_singleton _)
    simpa only [hPwkRule3_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      WeakKleeneVal.not_not] using h1
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [hPwkRule4_eq, realize_orTerm_wk, realize_andTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule5_eq, realize_orTerm_wk, realize_andTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h1 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule6_eq, realize_orTerm_wk, realize_andTerm_wk, realize_notTerm_wk,
      Term.realize_var, mem_pwkMat_designated_iff] at h1 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule7_eq, realize_orTerm_wk, realize_andTerm_wk, realize_notTerm_wk,
      Term.realize_var, mem_pwkMat_designated_iff] at h1 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule8_eq, realize_orTerm_wk, realize_notTerm_wk, realize_andTerm_wk,
      Term.realize_var, pwk_orTerm_designated_iff, pwk_not_andTerm_designated_iff] at h1 ⊢
    exact h1
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [hPwkRule9_eq, realize_orTerm_wk, realize_notTerm_wk, realize_andTerm_wk,
      Term.realize_var, mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule10_eq, realize_orTerm_wk, realize_notTerm_wk, realize_andTerm_wk,
      Term.realize_var, pwk_orTerm_designated_iff, pwk_not_andTerm_designated_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [hPwkRule11_eq, realize_orTerm_wk, realize_notTerm_wk, realize_andTerm_wk,
      Term.realize_var, mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule12_eq, realize_orTerm_wk, realize_notTerm_wk, realize_andTerm_wk,
      Term.realize_var, pwk_orTerm_designated_iff, pwk_not_andTerm_designated_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule13_eq, realize_orTerm_wk, Term.realize_var,
      pwk_orTerm_designated_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule14_eq, realize_orTerm_wk, Term.realize_var,
      pwk_orTerm_designated_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule15_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h1 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule16_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h1 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_singleton _)
    simp only [hPwkRule17_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h1 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [hPwkRule18_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · have h1 := hv _ (Set.mem_insert _ _)
    have h2 := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [hPwkRule19_eq, realize_orTerm_wk, realize_notTerm_wk, Term.realize_var,
      mem_pwkMat_designated_iff] at h1 h2 ⊢
    cases hvr : v r <;> cases hvp : v p <;> cases hvq : v q <;> simp_all
  · rw [hPwkRule20_eq] at hv ⊢
    have h1 := hv _ (Set.mem_singleton _)
    simp only [realize_orTerm_wk, Term.realize_var, pwk_orTerm_designated_iff] at h1
    exact h1.elim id id
  · rw [hPwkRule21_eq] at hv ⊢
    have h1 := hv _ (Set.mem_singleton _)
    simp only [realize_orTerm_wk, Term.realize_var, pwk_orTerm_designated_iff]
    exact Or.inl h1
  · rw [hPwkRule22_eq] at hv ⊢
    have h1 := hv _ (Set.mem_singleton _)
    simp only [realize_orTerm_wk, Term.realize_var, pwk_orTerm_designated_iff] at h1 ⊢
    exact h1.symm
  · rw [hPwkRule23_eq] at hv ⊢
    have h1 := hv _ (Set.mem_singleton _)
    simp only [realize_orTerm_wk, Term.realize_var, pwk_orTerm_designated_iff] at h1 ⊢
    exact or_assoc.symm.mp h1

/-- Soundness of `SetFmlaProvable (hPwk p q r)` with respect to `pwkMat.setFmlaRel P`. -/
theorem hPwk_sound (p q r : P) {Γ : Set (sigInfec.Term P)} {φ : sigInfec.Term P}
    (hd : SetFmlaProvable (hPwk p q r) Γ φ) : pwkMat.setFmlaRel P Γ φ :=
  SetFmlaCalculus.sound (hPwk_soundForMatrix p q r) hd

private lemma rPwk_vars_fresh (p q r : P) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ s ∈ (rPwk p q).schemas, ∀ φ ∈ s.premises ∪ s.conclusions, r ∉ φ.vars := by
  have hp_sub : (Term.var p : sigInfec.Term P).vars ⊆ ({p, q} : Set P) := by
    rw [Term.vars_var]
    exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hq_sub : (Term.var q : sigInfec.Term P).vars ⊆ ({p, q} : Set P) := by
    rw [Term.vars_var]
    exact Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hnot_sub : ∀ {a : sigInfec.Term P}, a.vars ⊆ ({p, q} : Set P) →
      (notTerm a).vars ⊆ ({p, q} : Set P) := by
    intro a ha
    rw [vars_notTerm]
    exact ha
  have hand_sub : ∀ {a b : sigInfec.Term P},
      a.vars ⊆ ({p, q} : Set P) → b.vars ⊆ ({p, q} : Set P) →
      (andTerm a b).vars ⊆ ({p, q} : Set P) := by
    intro a b ha hb
    rw [vars_andTerm]
    exact Set.union_subset ha hb
  have hor_sub : ∀ {a b : sigInfec.Term P},
      a.vars ⊆ ({p, q} : Set P) → b.vars ⊆ ({p, q} : Set P) →
      (orTerm a b).vars ⊆ ({p, q} : Set P) := by
    intro a b ha hb
    rw [vars_orTerm]
    exact Set.union_subset ha hb
  have hsub_schemas : ∀ s ∈ (rPwk p q).schemas, ∀ φ ∈ s.premises ∪ s.conclusions,
      φ.vars ⊆ ({p, q} : Set P) := by
    intro s hs φ hφ
    rw [rPwk_schemas_def] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [rPwkRule1_eq, Set.empty_union] at hφ
      rcases hφ with rfl | rfl
      · exact hp_sub
      · exact hnot_sub hp_sub
    · rw [rPwkRule2_eq] at hφ
      rcases hφ with rfl | rfl
      · exact hp_sub
      · exact hnot_sub (hnot_sub hp_sub)
    · rw [rPwkRule3_eq] at hφ
      rcases hφ with rfl | rfl
      · exact hnot_sub (hnot_sub hp_sub)
      · exact hp_sub
    · rw [rPwkRule4_eq] at hφ
      rcases hφ with (rfl | rfl) | rfl
      · exact hp_sub
      · exact hq_sub
      · exact hand_sub hp_sub hq_sub
    · rw [rPwkRule5_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hand_sub hp_sub hq_sub
      · exact hp_sub
      · exact hq_sub
    · rw [rPwkRule6_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hand_sub hp_sub hq_sub
      · exact hp_sub
      · exact hnot_sub hq_sub
    · rw [rPwkRule7_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hand_sub hp_sub hq_sub
      · exact hnot_sub hp_sub
      · exact hq_sub
    · rw [rPwkRule8_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hnot_sub (hand_sub hp_sub hq_sub)
      · exact hnot_sub hp_sub
      · exact hnot_sub hq_sub
    · rw [rPwkRule9_eq] at hφ
      rcases hφ with (rfl | rfl) | rfl
      · exact hp_sub
      · exact hnot_sub hp_sub
      · exact hand_sub hp_sub hq_sub
    · rw [rPwkRule10_eq] at hφ
      rcases hφ with rfl | rfl
      · exact hnot_sub hp_sub
      · exact hnot_sub (hand_sub hp_sub hq_sub)
    · rw [rPwkRule11_eq] at hφ
      rcases hφ with (rfl | rfl) | rfl
      · exact hq_sub
      · exact hnot_sub hq_sub
      · exact hand_sub hp_sub hq_sub
    · rw [rPwkRule12_eq] at hφ
      rcases hφ with rfl | rfl
      · exact hnot_sub hq_sub
      · exact hnot_sub (hand_sub hp_sub hq_sub)
    · rw [rPwkRule13_eq] at hφ
      rcases hφ with rfl | rfl
      · exact hp_sub
      · exact hor_sub hp_sub hq_sub
    · rw [rPwkRule14_eq] at hφ
      rcases hφ with rfl | rfl
      · exact hq_sub
      · exact hor_sub hp_sub hq_sub
    · rw [rPwkRule15_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hor_sub hp_sub hq_sub
      · exact hp_sub
      · exact hq_sub
    · rw [rPwkRule16_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hnot_sub (hor_sub hp_sub hq_sub)
      · exact hp_sub
      · exact hnot_sub hq_sub
    · rw [rPwkRule17_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hnot_sub (hor_sub hp_sub hq_sub)
      · exact hnot_sub hp_sub
      · exact hq_sub
    · rw [rPwkRule18_eq] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hnot_sub (hor_sub hp_sub hq_sub)
      · exact hnot_sub hp_sub
      · exact hnot_sub hq_sub
    · rw [rPwkRule19_eq] at hφ
      rcases hφ with (rfl | rfl) | rfl
      · exact hp_sub
      · exact hnot_sub hp_sub
      · exact hnot_sub (hor_sub hp_sub hq_sub)
    · rw [rPwkRule20_eq] at hφ
      rcases hφ with (rfl | rfl) | rfl
      · exact hq_sub
      · exact hnot_sub hq_sub
      · exact hnot_sub (hor_sub hp_sub hq_sub)
  intro s hs φ hφ hr
  have hr' := hsub_schemas s hs φ hφ hr
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hr'
  rcases hr' with rfl | rfl
  · exact hpr rfl
  · exact hqr rfl

/-- **Completeness of $\mathcal{H}_{\mathbf{PWK}}$** (`pwk.tex`):
the 23-schema finite $\textsc{Set-Fmla}$ calculus `hPwk p q r` axiomatizes `pwkMat.setFmlaRel P`
whenever `p, q, r` are pairwise distinct. -/
theorem hPwk_setFmlaProvable_eq_pwkMat {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SetFmlaProvable (hPwk p q r) = pwkMat.setFmlaRel P := by
  have hdisjLift_eq :
      SetFmlaProvable ((rPwk p q).disjLift orBinSchema r p q r) = pwkMat.setFmlaRel P := by
    rw [← pwkMat.setSetCompanion_setSetRel]
    refine setfmla_from_setset (rPwk_isFinitary p q) (rPwk_setSetProvable_eq_pwkMat hpq)
      (rPwk_vars_fresh p q r hpr hqr) hpq hpr hqr ?_
    rw [pwkMat.setSetCompanion_setSetRel]
    exact pwk_hasDisjProp
  ext Γ φ
  constructor
  · exact hPwk_sound p q r
  · intro hM
    rw [← hdisjLift_eq] at hM
    exact setFmlaProvable_mono_of_derivable (hPwk_derive_disjLift_rPwk hpq hpr hqr) hM

/-- Concrete finite-carrier witness over `Fin 3` instantiating `hPwk_setFmlaProvable_eq_pwkMat`.
-/
theorem hPwk_fin3_witness :
    (hPwk (0 : Fin 3) 1 2).schemas.Finite ∧
      (hPwk (0 : Fin 3) 1 2).IsFinitary ∧
      SetFmlaProvable (hPwk (0 : Fin 3) 1 2) = pwkMat.setFmlaRel (Fin 3) :=
  ⟨hPwk_finite_schemas 0 1 2, hPwk_isFinitary 0 1 2,
    hPwk_setFmlaProvable_eq_pwkMat (by decide) (by decide) (by decide)⟩

end PwkSetFmla

end WeakKleene
