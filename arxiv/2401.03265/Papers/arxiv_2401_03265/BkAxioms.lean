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
public import Papers.arxiv_2401_03265.BkSetSet
public import Papers.arxiv_2401_03265.BkStarSetSet
public import Papers.arxiv_2401_03265.BkLifting

/-!
# Derived Deduction Theorems and $\textsc{Set-Fmla}$ Completeness of $\mathcal{H}_{\mathbf{BK}}$

Formalization of the second half of the $\mathcal{H}_{\mathbf{BK}}$ development and the final
axiomatization theorem in Section 5 (`bk.tex`) of Vitor Greati, Sérgio Marcelino, and Umberto
Rivieccio, *Finite Hilbert systems for Weak Kleene logics* (`arXiv:2401.03265`):

1. **Derived rules $\mathbf{BK}_{29}$ and $\mathbf{BK}_{30}$**: `hBk_derive_rule29` and
   `hBk_derive_rule30` derivable in `hBk p q r s` without using `hBkRule1Star p q`.
2. **Contextual negation deduction theorem** (`prop:negdedthe`): `hBk_neg_dedthe` proving
   `Γ, A ∨ B, D ⊢ ¬D` implies `Γ, A ∨ B ⊢ ¬D` for `D ∈ {A, B}`, even when `hBkRule1Star p q` is
   used.
3. **Explosion elimination in contextual proofs** (`prop:dedthewithexppsi`):
   `hBk_dedthe_with_explosion` proving that any application of `hBkRule1Star p q` under context
   `Γ, A ∨ B, D₁` yields the sibling disjunct `D₂`.
4. **Contextual disjunction rule (`lem:disjunction`)**: `hBk_disjunction` establishing
   `Γ, A ∨ B, A ⊢ C` and `Γ, A ∨ B, B ⊢ C` iff `Γ, A ∨ B ⊢ C`.
5. **Completeness of $\mathcal{H}_{\mathbf{BK}}$**: `hBk_setFmlaProvable_eq_bkMat` proving
   $\vdash_{\mathcal{H}_{\mathbf{BK}}} = \vdash_{\mathbf{BK}}$ whenever `p, q, r, s` are pairwise
   distinct, together with the concrete `Fin 4` witness `hBk_fin4_witness`.

## Main declarations

- `WeakKleene.hBk_derive_rule29`, `WeakKleene.hBk_derive_rule30`.
- `WeakKleene.hBk_neg_dedthe`, `WeakKleene.hBk_dedthe_with_explosion`,
  `WeakKleene.hBk_disjunction`.
- `WeakKleene.hBk_setFmlaProvable_eq_bkMat`, `WeakKleene.hBk_fin4_witness`.

## Source correspondence

- `bk.tex` (`arXiv:2401.03265`):
  - Proposition deriving $\mathbf{BK}_{29}$ and $\mathbf{BK}_{30}$.
  - Proposition `\label{prop:negdedthe}`.
  - Proposition `\label{prop:dedthewithexppsi}`.
  - Lemma `\label{lem:disjunction}`.
  - Final Theorem establishing $\vdash_{\mathcal{H}_{\mathbf{BK}}} = \vdash_{\mathbf{BK}}$.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace WeakKleene

section BkSetFmlaCompleteness

variable {P : Type*}

private lemma hBk_subst2 {p q : P} (hpq : p ≠ q) (A B : sigInfec.Term P) :
    ∃ σ : P → sigInfec.Term P, σ p = A ∧ σ q = B := by
  classical
  exact ⟨fun x ↦ if x = p then A else B, by simp only [↓reduceIte],
    by simp only [hpq.symm, ↓reduceIte]⟩

private lemma hBk_rule4_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h1 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ A)
    (h2 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ B) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (andTerm A B) := by
  obtain ⟨σ, hσp, hσq⟩ := hBk_subst2 hpq A B
  simpa only [subst_andTerm, subst_var_eq, hσp, hσq] using
    hBk_apply_rule2
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule4 p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule4_eq p q) σ
      (by simpa only [subst_var_eq, hσp] using h1)
      (by simpa only [subst_var_eq, hσq] using h2)

private lemma hBk_rule5_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h1 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm A))
    (h2 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm B)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm (andTerm A B)) := by
  obtain ⟨σ, hσp, hσq⟩ := hBk_subst2 hpq A B
  simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
    hBk_apply_rule2
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule5 p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule5_eq p q) σ
      (by simpa only [subst_notTerm, subst_var_eq, hσp] using h1)
      (by simpa only [subst_notTerm, subst_var_eq, hσq] using h2)

private lemma hBk_rule6_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h1 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm A))
    (h2 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ B) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm (andTerm A B)) := by
  obtain ⟨σ, hσp, hσq⟩ := hBk_subst2 hpq A B
  simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
    hBk_apply_rule2
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule6 p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule6_eq p q) σ
      (by simpa only [subst_notTerm, subst_var_eq, hσp] using h1)
      (by simpa only [subst_var_eq, hσq] using h2)

private lemma hBk_rule7_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h1 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ A)
    (h2 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm B)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm (andTerm A B)) := by
  obtain ⟨σ, hσp, hσq⟩ := hBk_subst2 hpq A B
  simpa only [subst_notTerm, subst_andTerm, subst_var_eq, hσp, hσq] using
    hBk_apply_rule2
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule7 p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule7_eq p q) σ
      (by simpa only [subst_var_eq, hσp] using h1)
      (by simpa only [subst_notTerm, subst_var_eq, hσq] using h2)

private lemma hBk_rule15Star_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A B)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A (notTerm A)) := by
  obtain ⟨σ, hσp, hσq⟩ := hBk_subst2 hpq A B
  simpa only [subst_orTerm, subst_notTerm, subst_var_eq, hσp] using
    hBk_apply_rule1
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule15Star p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule15Star_eq p q) σ (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using h)

private lemma hBk_rule16Star_erase {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm A B)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm B (notTerm B)) := by
  obtain ⟨σ, hσp, hσq⟩ := hBk_subst2 hpq A B
  simpa only [subst_orTerm, subst_notTerm, subst_var_eq, hσq] using
    hBk_apply_rule1
      (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule16Star p q)
        (by rw [hBkNon1StarBase_def]; tauto))
      (hBkRule16Star_eq p q) σ (by simpa only [subst_orTerm, subst_var_eq, hσp, hσq] using h)

private lemma hBk_rule20 {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h1 : SetFmlaProvable (hBk p q r s) Γ (orTerm A B))
    (h2 : SetFmlaProvable (hBk p q r s) Γ (notTerm A)) :
    SetFmlaProvable (hBk p q r s) Γ B :=
  SetFmlaDeriv.cut_one h1
    (SetFmlaDeriv.cut_one (SetFmlaDeriv.mono h2 (Set.subset_insert _ _))
      (SetFmlaDeriv.mono_calculus Set.sdiff_subset
        (hBk_rule20_erase hpq
          (SetFmlaDeriv.refl _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (SetFmlaDeriv.refl _ (Set.mem_insert _ _)))))

private lemma hBk_rule23 {p q r s : P} (hpq : p ≠ q)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h : SetFmlaProvable (hBk p q r s) Γ (orTerm A B)) :
    SetFmlaProvable (hBk p q r s) Γ (orTerm B A) :=
  SetFmlaDeriv.cut_one h
    (SetFmlaDeriv.mono_calculus Set.sdiff_subset
      (hBk_rule23_erase hpq (SetFmlaDeriv.refl _ (Set.mem_insert _ _))))

private lemma hBk_derive_rule29_elim {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {U V Z : sigInfec.Term P}
    (hnU : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm U))
    (horV : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ
      (orTerm (notTerm V) (notTerm (notTerm V))))
    (hPrem1 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      {notTerm V, notTerm U} Z)
    (hPrem2 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q))
      {V, notTerm U} Z) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ Z := by
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  have h3 : SetFmlaProvable H₀ Γ (orTerm (notTerm (notTerm V)) (notTerm U)) :=
    hBk_rule24_erase hpq hpr hqr horV hnU
  have h4 : SetFmlaProvable H₀ Γ (orTerm (notTerm (notTerm V)) (notTerm V)) :=
    hBk_rule23_erase hpq horV
  have h5 : SetFmlaProvable H₀ Γ (impTerm (notTerm V) Z) := by
    rw [impTerm_eq]
    exact hBk_orLift_pair_cut hpq hpr hqr hps hqs hrs (notTerm (notTerm V)) h4 h3 hPrem1
  have h6 : SetFmlaProvable H₀ Γ
      (orTerm (notTerm (notTerm V)) (notTerm (notTerm (notTerm V)))) :=
    hBk_rule16Star_erase hpq horV
  have h7 : SetFmlaProvable H₀ Γ
      (orTerm (notTerm (notTerm (notTerm V))) (notTerm (notTerm V))) :=
    hBk_rule23_erase hpq h6
  have h8 : SetFmlaProvable H₀ Γ (orTerm (notTerm (notTerm (notTerm V))) V) :=
    hBk_orLift_singleton_cut hpq hpr hqr hps hqs hrs (notTerm (notTerm (notTerm V))) h7
      (hBk_rule3_erase (SetFmlaDeriv.refl H₀ (Set.mem_singleton (notTerm (notTerm V)))))
  have h9 : SetFmlaProvable H₀ Γ (orTerm (notTerm (notTerm (notTerm V))) (notTerm U)) :=
    hBk_rule24_erase hpq hpr hqr h3 hnU
  have h10 : SetFmlaProvable H₀ Γ (impTerm (notTerm (notTerm V)) Z) := by
    rw [impTerm_eq]
    exact hBk_orLift_pair_cut hpq hpr hqr hps hqs hrs (notTerm (notTerm (notTerm V)))
      h8 h9 hPrem2
  exact hBk_derive_rule26 hpq
    (hBk_derive_rule28 hpq hpr hqr hps hqs hrs h5 h10) horV

/-- **Derived Rule $\mathbf{BK}_{29}$** (`bk.tex`): $\{\neg A \lor \neg B\} / \neg(A \land B)$,
derivable without $\mathbf{BK}_{1\star}$. -/
theorem hBk_derive_rule29 {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ
      (orTerm (notTerm A) (notTerm B))) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (notTerm (andTerm A B)) := by
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  have hbranchL : SetFmlaProvable H₀
      (insert (notTerm A)
        (insert (orTerm (notTerm A) (notTerm B)) {orTerm (notTerm B) (notTerm (notTerm B))}))
      (notTerm (andTerm A B)) :=
    hBk_derive_rule29_elim hpq hpr hqr hps hqs hrs
      (SetFmlaDeriv.refl H₀ (Set.mem_insert _ _))
      (SetFmlaDeriv.refl H₀
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      (hBk_rule5_erase hpq
        (SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_singleton (notTerm A))))
        (SetFmlaDeriv.refl H₀ (Set.mem_insert (notTerm B) _)))
      (hBk_rule6_erase hpq
        (SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_singleton (notTerm A))))
        (SetFmlaDeriv.refl H₀ (Set.mem_insert B _)))
  have hbranchR : SetFmlaProvable H₀
      (insert (notTerm B)
        (insert (orTerm (notTerm A) (notTerm B)) {orTerm (notTerm A) (notTerm (notTerm A))}))
      (notTerm (andTerm A B)) :=
    hBk_derive_rule29_elim hpq hpr hqr hps hqs hrs
      (SetFmlaDeriv.refl H₀ (Set.mem_insert _ _))
      (SetFmlaDeriv.refl H₀
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      (hBk_rule5_erase hpq
        (SetFmlaDeriv.refl H₀ (Set.mem_insert (notTerm A) _))
        (SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_singleton (notTerm B)))))
      (hBk_rule7_erase hpq
        (SetFmlaDeriv.refl H₀ (Set.mem_insert A _))
        (SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_singleton (notTerm B)))))
  have himpL := hBk_dedthe_without_oneStar hpq hpr hqr hps hqs hrs (Or.inl rfl) hbranchL
  have himpR := hBk_dedthe_without_oneStar hpq hpr hqr hps hqs hrs (Or.inr rfl) hbranchR
  have hL_split : SetFmlaProvable H₀ Γ (orTerm (notTerm A) (notTerm (notTerm A))) :=
    hBk_rule15Star_erase hpq h
  have hR_split : SetFmlaProvable H₀ Γ (orTerm (notTerm B) (notTerm (notTerm B))) :=
    hBk_rule16Star_erase hpq h
  have hG_impL : SetFmlaProvable H₀ Γ (impTerm (notTerm A) (notTerm (andTerm A B))) := by
    refine SetFmlaDeriv.cut himpL fun φ hφ ↦ ?_
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
    · exact h
    · rw [Set.mem_singleton_iff.mp hφ']
      exact hR_split
  have hG_impR : SetFmlaProvable H₀ Γ (impTerm (notTerm B) (notTerm (andTerm A B))) := by
    refine SetFmlaDeriv.cut himpR fun φ hφ ↦ ?_
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
    · exact h
    · rw [Set.mem_singleton_iff.mp hφ']
      exact hL_split
  exact hBk_derive_rule26 hpq
    (hBk_derive_rule28 hpq hpr hqr hps hqs hrs hG_impL hG_impR) h

/-- **Derived Rule $\mathbf{BK}_{30}$** (`bk.tex`): $\{A \to B\} / \neg(B \land \neg B)$,
derivable without $\mathbf{BK}_{1\star}$. -/
theorem hBk_derive_rule30 {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (h : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (impTerm A B)) :
    SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ
      (notTerm (andTerm B (notTerm B))) := by
  rw [impTerm_eq] at h
  have h16 : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ (orTerm B (notTerm B)) :=
    hBk_rule16Star_erase hpq h
  have h16' : SetFmlaProvable ((hBk p q r s).erase (hBkRule1Star p q)) Γ
      (orTerm (notTerm B) (notTerm (notTerm B))) :=
    hBk_rule16Star_erase hpq h16
  exact hBk_derive_rule29 hpq hpr hqr hps hqs hrs h16'

private lemma hBk_neg_dedthe_left {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B : sigInfec.Term P}
    (hd : SetFmlaProvable (hBk p q r s) (insert A (insert (orTerm A B) Γ)) (notTerm A)) :
    SetFmlaProvable (hBk p q r s) (insert (orTerm A B) Γ) (notTerm A) := by
  let H₀ := (hBk p q r s).erase (hBkRule1Star p q)
  obtain ⟨seq, hvalid, st, hst, hstf⟩ :=
    (setFmlaProvable_iff_exists_seq (hBk_isFinitary p q r s)).mp hd
  rcases hvalid.split_first_usesRule (hBkRule1Star p q) with hfree | ⟨k, σ, _, _, hpre⟩
  · obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp hst
    have hd0 : SetFmlaProvable H₀ (insert A (insert (orTerm A B) Γ)) (notTerm A) := by
      have hp := setFmlaSeqValid_to_provable hfree i hi
      rwa [his, hstf] at hp
    have himp := hBk_dedthe_without_oneStar hpq hpr hqr hps hqs hrs (Or.inl rfl) hd0
    rw [impTerm_eq] at himp
    have h22 : SetFmlaProvable H₀ (insert (orTerm A B) Γ) (notTerm A) := by
      simpa only [subst_var_eq] using
        hBk_apply_rule1
          (hBk_mem_erase_oneStar_of_non1Star p q r s (hBkRule22 p)
            (by rw [hBkNon1StarBase_def]; tauto))
          (hBkRule22_eq p) (fun _ ↦ notTerm A)
          (by simpa only [subst_orTerm, subst_var_eq] using himp)
    exact SetFmlaDeriv.mono_calculus Set.sdiff_subset h22
  · have hC : SetFmlaProvable H₀ (insert A (insert (orTerm A B) Γ)) (σ p) := by
      simpa only [subst_var_eq] using
        hpre (Term.var p) (by rw [hBkRule1Star_eq]; exact Set.mem_insert _ _)
    have hnC : SetFmlaProvable H₀ (insert A (insert (orTerm A B) Γ)) (notTerm (σ p)) := by
      simpa only [subst_notTerm, subst_var_eq] using
        hpre (notTerm (Term.var p))
          (by rw [hBkRule1Star_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have himpC := hBk_dedthe_without_oneStar hpq hpr hqr hps hqs hrs (Or.inl rfl) hC
    have himpnC := hBk_dedthe_without_oneStar hpq hpr hqr hps hqs hrs (Or.inl rfl) hnC
    have hNegConj : SetFmlaProvable H₀ (insert (orTerm A B) Γ)
        (notTerm (andTerm (σ p) (notTerm (σ p)))) :=
      hBk_derive_rule30 hpq hpr hqr hps hqs hrs himpC
    rw [impTerm_eq] at himpC himpnC
    have hConjBase :
        SetFmlaProvable H₀ {σ p, notTerm (σ p)} (andTerm (σ p) (notTerm (σ p))) :=
      hBk_rule4_erase hpq
        (SetFmlaDeriv.refl H₀ (Set.mem_insert _ _))
        (SetFmlaDeriv.refl H₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hOrConj : SetFmlaProvable H₀ (insert (orTerm A B) Γ)
        (orTerm (notTerm A) (andTerm (σ p) (notTerm (σ p)))) :=
      hBk_orLift_pair_cut hpq hpr hqr hps hqs hrs (notTerm A) himpC himpnC hConjBase
    have h20 : SetFmlaProvable H₀ (insert (orTerm A B) Γ) (notTerm A) :=
      hBk_rule20_erase hpq (hBk_rule23_erase hpq hOrConj) hNegConj
    exact SetFmlaDeriv.mono_calculus Set.sdiff_subset h20

/-- **Contextual Negation Deduction Theorem (`prop:negdedthe`, `bk.tex`)**:
if `D ∈ {A, B}` and `Γ, A ∨ B, D ⊢ ¬D` in `hBk p q r s` (possibly using `hBkRule1Star p q`),
then `Γ, A ∨ B ⊢ ¬D` in `hBk p q r s`. -/
theorem hBk_neg_dedthe {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B D : sigInfec.Term P}
    (hD : D = A ∨ D = B)
    (hd : SetFmlaProvable (hBk p q r s) (insert D (insert (orTerm A B) Γ)) (notTerm D)) :
    SetFmlaProvable (hBk p q r s) (insert (orTerm A B) Γ) (notTerm D) := by
  rcases hD with hDA | hDB
  · subst hDA
    exact hBk_neg_dedthe_left hpq hpr hqr hps hqs hrs hd
  · subst hDB
    have hdSwap :
        SetFmlaProvable (hBk p q r s) (insert D (insert (orTerm D A) Γ)) (notTerm D) := by
      refine SetFmlaDeriv.cut hd fun φ hφ ↦ ?_
      rcases Set.mem_insert_iff.mp hφ with hφD | hφ'
      · rw [hφD]
        exact SetFmlaDeriv.refl _ (Set.mem_insert _ _)
      · rcases Set.mem_insert_iff.mp hφ' with hφAD | hφΓ
        · rw [hφAD]
          exact hBk_rule23 hpq (SetFmlaDeriv.refl _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact SetFmlaDeriv.refl _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hφΓ))
    have hres := hBk_neg_dedthe_left hpq hpr hqr hps hqs hrs hdSwap
    refine SetFmlaDeriv.cut hres fun φ hφ ↦ ?_
    rcases Set.mem_insert_iff.mp hφ with hφDA | hφΓ
    · rw [hφDA]
      exact hBk_rule23 hpq (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
    · exact SetFmlaDeriv.refl _ (Set.mem_insert_of_mem _ hφΓ)

/-- **Explosion Elimination in Contextual Proofs (`prop:dedthewithexppsi`, `bk.tex`)**:
if a valid linear sequence proof `seq` in `hBk p q r s` from `Γ, A ∨ B, D₁` applies
`hBkRule1Star p q`, then the sibling disjunct `D₂` is derivable from `Γ, A ∨ B` in `hBk p q r s`.
Stating `(D₁ = A ∧ D₂ = B) ∨ (D₁ = B ∧ D₂ = A)` avoids requiring `A ≠ B` while covering all
formula pairs; omitting an unused final goal formula parameter yields the unconditional form from
any valid explosion-containing sequence. -/
theorem hBk_dedthe_with_explosion {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B D₁ D₂ : sigInfec.Term P}
    (hD : (D₁ = A ∧ D₂ = B) ∨ (D₁ = B ∧ D₂ = A))
    (seq : List (SetFmlaStep sigInfec P))
    (hvalid : SetFmlaSeqValid (hBk p q r s) (insert D₁ (insert (orTerm A B) Γ)) seq)
    (hexp : ∃ st ∈ seq, st.UsesRule (hBkRule1Star p q)) :
    SetFmlaProvable (hBk p q r s) (insert (orTerm A B) Γ) D₂ := by
  have hnD1_from :
      SetFmlaProvable (hBk p q r s) (insert D₁ (insert (orTerm A B) Γ)) (notTerm D₁) := by
    rcases hvalid.split_first_usesRule (hBkRule1Star p q) with hfree | ⟨_, σ, _, _, hpre⟩
    · rcases hexp with ⟨st, hst, huse⟩
      obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp hst
      have hi_step := hfree i hi
      rw [← his] at huse
      cases hget : seq[i] with
      | hyp _ =>
        rw [hget] at huse
        exact False.elim huse
      | rule ru τ =>
        rw [hget] at huse hi_step
        exact False.elim (hi_step.1.2 huse)
    · have h1 := SetFmlaDeriv.mono_calculus (H₁ := (hBk p q r s).erase (hBkRule1Star p q))
        (H₂ := hBk p q r s) Set.sdiff_subset
        (by
          simpa only [subst_var_eq] using
            hpre (Term.var p) (by rw [hBkRule1Star_eq]; exact Set.mem_insert _ _))
      have h2 := SetFmlaDeriv.mono_calculus (H₁ := (hBk p q r s).erase (hBkRule1Star p q))
        (H₂ := hBk p q r s) Set.sdiff_subset
        (by
          simpa only [subst_notTerm, subst_var_eq] using
            hpre (notTerm (Term.var p))
              (by rw [hBkRule1Star_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      obtain ⟨σ', hσ'p, hσ'q⟩ := hBk_subst2 hpq (σ p) (notTerm D₁)
      simpa only [subst_var_eq, hσ'q] using
        hBk_apply_rule2 (by rw [hBk_schemas_def]; exact Set.mem_insert _ _)
          (hBkRule1Star_eq p q) σ'
          (by simpa only [subst_var_eq, hσ'p] using h1)
          (by simpa only [subst_notTerm, subst_var_eq, hσ'p] using h2)
  have hD1_mem : D₁ = A ∨ D₁ = B := hD.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnD1 := hBk_neg_dedthe hpq hpr hqr hps hqs hrs hD1_mem hnD1_from
  have hAB : SetFmlaProvable (hBk p q r s) (insert (orTerm A B) Γ) (orTerm A B) :=
    SetFmlaDeriv.refl _ (Set.mem_insert _ _)
  rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hBk_rule20 hpq hAB hnD1
  · exact hBk_rule20 hpq (hBk_rule23 hpq hAB) hnD1

/-- **Contextual Disjunction Rule (`lem:disjunction`, `bk.tex`)**:
for all `Γ, A, B, C`, `Γ, A ∨ B, A ⊢ C` and `Γ, A ∨ B, B ⊢ C` in `hBk p q r s` if and only if
`Γ, A ∨ B ⊢ C`. -/
theorem hBk_disjunction {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {Γ : Set (sigInfec.Term P)} {A B C : sigInfec.Term P} :
    (SetFmlaProvable (hBk p q r s) (insert A (insert (orTerm A B) Γ)) C ∧
        SetFmlaProvable (hBk p q r s) (insert B (insert (orTerm A B) Γ)) C) ↔
      SetFmlaProvable (hBk p q r s) (insert (orTerm A B) Γ) C := by
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨seqA, hvalidA, stA, hstA, hstAf⟩ :=
      (setFmlaProvable_iff_exists_seq (hBk_isFinitary p q r s)).mp hA
    obtain ⟨seqB, hvalidB, stB, hstB, hstBf⟩ :=
      (setFmlaProvable_iff_exists_seq (hBk_isFinitary p q r s)).mp hB
    by_cases hexpA : ∃ st ∈ seqA, st.UsesRule (hBkRule1Star p q)
    · exact SetFmlaDeriv.cut_one
        (hBk_dedthe_with_explosion hpq hpr hqr hps hqs hrs (Or.inl ⟨rfl, rfl⟩) seqA hvalidA hexpA)
        hB
    · by_cases hexpB : ∃ st ∈ seqB, st.UsesRule (hBkRule1Star p q)
      · exact SetFmlaDeriv.cut_one
          (hBk_dedthe_with_explosion hpq hpr hqr hps hqs hrs
            (Or.inr ⟨rfl, rfl⟩) seqB hvalidB hexpB)
          hA
      · push Not at hexpA hexpB
        have hAC := hBk_dedthe_seq_without_oneStar hpq hpr hqr hps hqs hrs (Or.inl rfl)
          seqA hvalidA hexpA ⟨stA, hstA, hstAf⟩
        have hBC := hBk_dedthe_seq_without_oneStar hpq hpr hqr hps hqs hrs (Or.inr rfl)
          seqB hvalidB hexpB ⟨stB, hstB, hstBf⟩
        have hAB_imp := hBk_derive_rule28 hpq hpr hqr hps hqs hrs hAC hBC
        have hres := hBk_derive_rule26 hpq hAB_imp
          (SetFmlaDeriv.refl _ (Set.mem_insert (orTerm A B) Γ))
        exact SetFmlaDeriv.mono_calculus Set.sdiff_subset hres
  · intro hC
    exact ⟨SetFmlaDeriv.mono hC (Set.subset_insert A _),
      SetFmlaDeriv.mono hC (Set.subset_insert B _)⟩

private lemma rBkStar_singleConclusion_to_hBk {p q r s : P}
    {Γ : Set (sigInfec.Term P)} {φ : sigInfec.Term P}
    {r_ss : SetSetRule sigInfec P} {r_sf : SetFmlaRule sigInfec P}
    (hrBase : r_sf ∈ hBkNon1StarBase p q r)
    (hpre_eq : r_sf.premises = r_ss.premises)
    (hconc_eq : r_ss.conclusions = {r_sf.conclusion})
    (σ : P → sigInfec.Term P)
    (hpre : ∀ γ ∈ r_ss.premises, γ.subst σ ∈ Γ)
    (ih : ∀ δ ∈ r_ss.conclusions, SetFmlaProvable (hBk p q r s) (insert (δ.subst σ) Γ) φ) :
    SetFmlaProvable (hBk p q r s) Γ φ := by
  have hr_sf : r_sf ∈ (hBk p q r s).schemas := by
    rw [hBk_schemas_def]
    exact Set.mem_insert_of_mem _ (Or.inl hrBase)
  have hc : SetFmlaProvable (hBk p q r s) Γ (r_sf.conclusion.subst σ) :=
    SetFmlaDeriv.rule σ hr_sf fun γ hγ ↦ SetFmlaDeriv.refl _ (hpre γ (hpre_eq ▸ hγ))
  have hd_child : SetFmlaProvable (hBk p q r s) (insert (r_sf.conclusion.subst σ) Γ) φ :=
    ih r_sf.conclusion (hconc_eq ▸ Set.mem_singleton _)
  exact SetFmlaDeriv.cut_one hc hd_child

private lemma rBkStar_derivIn_to_hBk {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    {φ : sigInfec.Term P} {S Γ Δ : Set (sigInfec.Term P)}
    (d : SetSetDerivIn (rBkStar p q) S Γ Δ) (hΔ : Δ = {φ}) :
    SetFmlaProvable (hBk p q r s) Γ φ := by
  induction d with
  | @overlap Γ Δ hov =>
    rcases hov with ⟨ψ, hψΓ, hψΔ⟩
    rw [hΔ, Set.mem_singleton_iff] at hψΔ
    subst hψΔ
    exact SetFmlaDeriv.refl _ hψΓ
  | @step Γ Δ ru σ hru hpre _ _ ih =>
    rw [rBkStar_schemas_def] at hru
    rcases hru with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨σ', hσ'p, hσ'q⟩ := hBk_subst2 hpq (σ p) φ
      have h1 : σ p ∈ Γ := by
        simpa only [subst_var_eq] using
          hpre (Term.var p) (by rw [rBkRule1_eq]; exact Set.mem_insert _ _)
      have h2 : notTerm (σ p) ∈ Γ := by
        simpa only [subst_notTerm, subst_var_eq] using
          hpre (notTerm (Term.var p))
            (by rw [rBkRule1_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simpa only [subst_var_eq, hσ'q] using
        hBk_apply_rule2 (by rw [hBk_schemas_def]; exact Set.mem_insert _ _)
          (hBkRule1Star_eq p q) σ'
          (SetFmlaDeriv.refl _ (by simpa only [subst_var_eq, hσ'p] using h1))
          (SetFmlaDeriv.refl _ (by simpa only [subst_notTerm, subst_var_eq, hσ'p] using h2))
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule2 p)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule3 p)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule4 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule5 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule6 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule7 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule8Star p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule9Star p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule10 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule11 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule12 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule13 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule14 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule15Star p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule16Star p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule17 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule18 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · exact rBkStar_singleConclusion_to_hBk (r_sf := hBkRule19 p q)
        (by rw [hBkNon1StarBase_def]; tauto) rfl rfl σ hpre fun δ hδ ↦ ih δ hδ hΔ
    · have horMem : orTerm (σ p) (σ q) ∈ Γ := by
        simpa only [subst_orTerm, subst_var_eq] using
          hpre (orTerm (Term.var p) (Term.var q)) (by rw [rBkRule20_eq]; exact Set.mem_singleton _)
      have hA := ih (Term.var p) (by rw [rBkRule20_eq]; exact Set.mem_insert _ _) hΔ
      have hB := ih (Term.var q)
        (by rw [rBkRule20_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)) hΔ
      simp only [subst_var_eq] at hA hB
      have hdis := (hBk_disjunction hpq hpr hqr hps hqs hrs (Γ := Γ) (A := σ p) (B := σ q)
        (C := φ)).mp
        ⟨SetFmlaDeriv.mono hA (Set.insert_subset_insert (Set.subset_insert _ _)),
          SetFmlaDeriv.mono hB (Set.insert_subset_insert (Set.subset_insert _ _))⟩
      rwa [Set.insert_eq_of_mem horMem] at hdis

/-- **Finite $\textsc{Set-Fmla}$ Axiomatization of Bochvar/Kleene External Logic $\mathbf{BK}$**
(`bk.tex`, final Theorem): the 47-schema finite calculus `hBk p q r s` satisfies
$\vdash_{\mathcal{H}_{\mathbf{BK}}} = \vdash_{\mathbf{BK}}$ whenever `p, q, r, s` are pairwise
distinct. -/
theorem hBk_setFmlaProvable_eq_bkMat {p q r s : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) :
    SetFmlaProvable (hBk p q r s) = bkMat.setFmlaRel P := by
  ext Γ φ
  constructor
  · exact hBk_sound p q r s
  · intro hM
    rw [← bkMat.setSetCompanion_setSetRel, setSetCompanion_iff,
      ← rBkStar_setSetProvable_eq_bkMat hpq, setSetProvable_iff] at hM
    rcases hM with ⟨d⟩
    exact rBkStar_derivIn_to_hBk hpq hpr hqr hps hqs hrs d rfl

/-- Concrete finite-carrier witness over `Fin 4` jointly instantiating the distinct-variable
hypotheses, finite schema count, finitariness, soundness, and completeness of `hBk`. -/
theorem hBk_fin4_witness :
    (hBk (0 : Fin 4) 1 2 3).schemas.Finite ∧
      (hBk (0 : Fin 4) 1 2 3).IsFinitary ∧
      (hBk (0 : Fin 4) 1 2 3).SoundForMatrix bkMat ∧
      SetFmlaProvable (hBk (0 : Fin 4) 1 2 3) = bkMat.setFmlaRel (Fin 4) :=
  ⟨hBk_finite_schemas 0 1 2 3, hBk_isFinitary 0 1 2 3, hBk_soundForMatrix 0 1 2 3,
    hBk_setFmlaProvable_eq_bkMat (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩

end BkSetFmlaCompleteness

end WeakKleene
