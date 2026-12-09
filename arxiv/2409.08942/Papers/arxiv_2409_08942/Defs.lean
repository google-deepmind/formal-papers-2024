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

public import Papers.arxiv_2409_08942.Prerequisites.Logic.NonClassical.RelevantLogic.Syntax

/-!
# Lericone Sequences, $c$-Free Sequences, and the $c$-Transform

Lericone sequences (`LericoneSeq`, modeling $\mathsf{LRCN}$) and $c$-free lericone sequences
(`Lrn`, modeling $\mathsf{LRN}$), canonical embeddings (`Lrn.toLericoneSeq`, `Lrn.snocC`) and the
sum equivalence $\mathsf{LRN} \oplus \mathsf{LRN} \simeq \mathsf{LRCN}$ (`LericoneSeq.sumEquiv`),
concatenation (`Lrn.append`) and left-action prepending (`Lrn.prepend`), and the $c$-transform
$t : \mathsf{LRN} \to \mathsf{LRCN}$ (`Lrn.cTransform`) with its left-step recursion identities
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_08942.LericoneSeq`, `Papers.arxiv_2409_08942.Lrn`,
  `Papers.arxiv_2409_08942.LericoneSeq.isCFree`, `Papers.arxiv_2409_08942.LericoneSeq.IsCFree`.
- `Papers.arxiv_2409_08942.Lrn.toLericoneSeq`, `Papers.arxiv_2409_08942.Lrn.snocC`,
  `Papers.arxiv_2409_08942.Lrn.append`, `Papers.arxiv_2409_08942.Lrn.prepend`,
  `Papers.arxiv_2409_08942.Lrn.eq_eps_or_append_symbol`.
- `Papers.arxiv_2409_08942.Lrn.cTransform`, `Papers.arxiv_2409_08942.Lrn.cTransform_l`,
  `Papers.arxiv_2409_08942.Lrn.cTransform_r`, `Papers.arxiv_2409_08942.Lrn.cTransform_n`,
  `Papers.arxiv_2409_08942.Lrn.cTransform_eq_toLericoneSeq_iff`.
- `Papers.arxiv_2409_08942.LericoneSeq.dropTrailingC?`,
  `Papers.arxiv_2409_08942.LericoneSeq.toLrn`,
  `Papers.arxiv_2409_08942.LericoneSeq.eq_toLericoneSeq_or_eq_snocC`,
  `Papers.arxiv_2409_08942.LericoneSeq.sumEquiv`.

## Source correspondence

Formalizes Section 3 sequence definitions and $c$-transform lemmas of
Shawn Standefer, Shay Allen Logan, and Thomas Macaulay Ferguson, *Topics, Non-Uniform
Substitutions, and Variable Sharing* (`arXiv:2409.08942v1`,
`main.tex`):

- Definition 1 & $\mathsf{LRN}$ (`main.tex` lines 139–150): `LericoneSeq`, `Lrn`,
  `LericoneSeq.IsCFree`, `Lrn.toLericoneSeq`, `Lrn.snocC`,
  `LericoneSeq.eq_toLericoneSeq_or_eq_snocC`, `LericoneSeq.sumEquiv`, `Lrn.append`, `Lrn.prepend`.
- Definition 4 & Lemma 1 (`main.tex` lines 241–276): `Lrn.cTransform`,
  `Lrn.cTransform_eq_toLericoneSeq_iff`, `Lrn.cTransform_l`, `Lrn.cTransform_r`,
  `Lrn.cTransform_n`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Lericone Sequences (`LRCN`) and $c$-Free Sequences (`LRN`) -/

/-- Lericone sequences $\mathsf{LRCN}$ recording left (`l`), right (`r`), conditional-root (`c`),
and negation (`n`) nesting paths, generated from `eps` ($\varepsilon$) and `c`. -/
inductive LericoneSeq : Type
  /-- Empty lericone sequence $\varepsilon$. -/
  | eps : LericoneSeq
  /-- Single-element conditional-root sequence $c$. -/
  | c : LericoneSeq
  /-- Left-antecedent prefix $l\overline{x}$. -/
  | l (tail : LericoneSeq) : LericoneSeq
  /-- Right-consequent prefix $r\overline{x}$. -/
  | r (tail : LericoneSeq) : LericoneSeq
  /-- Negation prefix $n\overline{x}$. -/
  | n (tail : LericoneSeq) : LericoneSeq
  deriving DecidableEq

/-- $c$-free lericone sequences $\mathsf{LRN}$ over the alphabet $\{l, r, n\}$. -/
inductive Lrn : Type
  /-- Empty $c$-free sequence $\varepsilon$. -/
  | eps : Lrn
  /-- Left-antecedent prefix $l\overline{x}$. -/
  | l (tail : Lrn) : Lrn
  /-- Right-consequent prefix $r\overline{x}$. -/
  | r (tail : Lrn) : Lrn
  /-- Negation prefix $n\overline{x}$. -/
  | n (tail : Lrn) : Lrn
  deriving DecidableEq

namespace LericoneSeq

/-- `LericoneSeq` is inhabited by `eps`. -/
instance instInhabited : Inhabited LericoneSeq := ⟨.eps⟩

/-- `LericoneSeq` has distinct elements `eps` and `c`. -/
instance instNontrivial : Nontrivial LericoneSeq := ⟨⟨.eps, .c, by rintro ⟨⟩⟩⟩

/-- Boolean test checking whether a lericone sequence contains no occurrence of `c`. -/
def isCFree : LericoneSeq → Bool
  | .eps => true
  | .c => false
  | .l s | .r s | .n s => s.isCFree

lemma isCFree_def (s : LericoneSeq) :
    s.isCFree = match s with
      | .eps => true
      | .c => false
      | .l t | .r t | .n t => t.isCFree := by cases s <;> rfl

@[simp, grind =] theorem isCFree_eps : eps.isCFree = true := rfl
@[simp, grind =] theorem isCFree_c : c.isCFree = false := rfl
@[simp, grind =] theorem isCFree_l (s : LericoneSeq) : (l s).isCFree = s.isCFree := rfl
@[simp, grind =] theorem isCFree_r (s : LericoneSeq) : (r s).isCFree = s.isCFree := rfl
@[simp, grind =] theorem isCFree_n (s : LericoneSeq) : (n s).isCFree = s.isCFree := rfl

/-- Predicate characterizing $c$-free lericone sequences ($\mathsf{LRN} \subseteq
\mathsf{LRCN}$). -/
def IsCFree (s : LericoneSeq) : Prop := s.isCFree = true

lemma isCFreeProp_def (s : LericoneSeq) : s.IsCFree = (s.isCFree = true) := rfl

@[simp, grind =] theorem isCFree_iff {s : LericoneSeq} : s.IsCFree ↔ s.isCFree = true := Iff.rfl

/-- Decidability of `LericoneSeq.IsCFree`. -/
instance instDecidableIsCFree (s : LericoneSeq) : Decidable s.IsCFree :=
  inferInstanceAs (Decidable (s.isCFree = true))

end LericoneSeq

/-! ### Canonical Embeddings, Concatenation, Prepending, and the $c$-Transform -/

namespace Lrn

/-- `Lrn` is inhabited by `eps`. -/
instance instInhabited : Inhabited Lrn := ⟨.eps⟩

/-- `Lrn` has distinct elements `eps` and `l eps`. -/
instance instNontrivial : Nontrivial Lrn := ⟨⟨.eps, .l .eps, by rintro ⟨⟩⟩⟩

/-- Canonical inclusion $\mathsf{LRN} \hookrightarrow \mathsf{LRCN}$. -/
def toLericoneSeq : Lrn → LericoneSeq
  | .eps => .eps
  | .l x => .l x.toLericoneSeq
  | .r x => .r x.toLericoneSeq
  | .n x => .n x.toLericoneSeq

lemma toLericoneSeq_def (x : Lrn) :
    x.toLericoneSeq = match x with
      | .eps => .eps
      | .l y => .l y.toLericoneSeq
      | .r y => .r y.toLericoneSeq
      | .n y => .n y.toLericoneSeq := by cases x <;> rfl

@[simp, grind =] theorem toLericoneSeq_eps : eps.toLericoneSeq = .eps := rfl
@[simp, grind =] theorem toLericoneSeq_l (x : Lrn) : (l x).toLericoneSeq = .l x.toLericoneSeq := rfl
@[simp, grind =] theorem toLericoneSeq_r (x : Lrn) : (r x).toLericoneSeq = .r x.toLericoneSeq := rfl
@[simp, grind =] theorem toLericoneSeq_n (x : Lrn) : (n x).toLericoneSeq = .n x.toLericoneSeq := rfl

@[simp, grind =] theorem toLericoneSeq_eq_eps_iff {x : Lrn} :
    x.toLericoneSeq = .eps ↔ x = .eps := by cases x <;> simp

/-- `Lrn.toLericoneSeq` is injective. -/
theorem toLericoneSeq_injective : Function.Injective toLericoneSeq
  | .eps, .eps, _ => rfl
  | .l _, .l _, h => congrArg l (toLericoneSeq_injective (LericoneSeq.l.inj h))
  | .r _, .r _, h => congrArg r (toLericoneSeq_injective (LericoneSeq.r.inj h))
  | .n _, .n _, h => congrArg n (toLericoneSeq_injective (LericoneSeq.n.inj h))

@[simp, grind =] theorem toLericoneSeq_inj {x y : Lrn} :
    x.toLericoneSeq = y.toLericoneSeq ↔ x = y := toLericoneSeq_injective.eq_iff

@[simp, grind =] theorem isCFree_toLericoneSeq (x : Lrn) : x.toLericoneSeq.isCFree = true := by
  induction x <;> simp [*]

/-- Appending $c$ on the right of $\overline{x} \in \mathsf{LRN}$ to form $\overline{x}c$. -/
def snocC : Lrn → LericoneSeq
  | .eps => .c
  | .l x => .l x.snocC
  | .r x => .r x.snocC
  | .n x => .n x.snocC

lemma snocC_def (x : Lrn) :
    x.snocC = match x with
      | .eps => .c
      | .l y => .l y.snocC
      | .r y => .r y.snocC
      | .n y => .n y.snocC := by cases x <;> rfl

@[simp, grind =] theorem snocC_eps : eps.snocC = .c := rfl
@[simp, grind =] theorem snocC_l (x : Lrn) : (l x).snocC = .l x.snocC := rfl
@[simp, grind =] theorem snocC_r (x : Lrn) : (r x).snocC = .r x.snocC := rfl
@[simp, grind =] theorem snocC_n (x : Lrn) : (n x).snocC = .n x.snocC := rfl

@[simp] theorem snocC_ne_eps (x : Lrn) : x.snocC ≠ .eps := by cases x <;> rintro ⟨⟩

/-- `Lrn.snocC` is injective. -/
theorem snocC_injective : Function.Injective snocC
  | .eps, .eps, _ => rfl
  | .l _, .l _, h => congrArg l (snocC_injective (LericoneSeq.l.inj h))
  | .r _, .r _, h => congrArg r (snocC_injective (LericoneSeq.r.inj h))
  | .n _, .n _, h => congrArg n (snocC_injective (LericoneSeq.n.inj h))

@[simp, grind =] theorem snocC_inj {x y : Lrn} : x.snocC = y.snocC ↔ x = y :=
  snocC_injective.eq_iff

@[simp, grind =] theorem isCFree_snocC (x : Lrn) : x.snocC.isCFree = false := by
  induction x <;> simp [*]

@[simp] theorem toLericoneSeq_ne_snocC (x y : Lrn) : x.toLericoneSeq ≠ y.snocC := by
  intro h
  have hc := congrArg LericoneSeq.isCFree h
  simp at hc

/-- Concatenation $\overline{x}\overline{y}$ in $\mathsf{LRN}$. -/
def append : Lrn → Lrn → Lrn
  | .eps, y => y
  | .l x, y => .l (x.append y)
  | .r x, y => .r (x.append y)
  | .n x, y => .n (x.append y)

/-- `Append` instance on `Lrn`. -/
instance instAppend : Append Lrn := ⟨append⟩

@[simp, grind =] theorem eps_append (y : Lrn) : eps ++ y = y := rfl
@[simp, grind =] theorem l_append (x y : Lrn) : l x ++ y = l (x ++ y) := rfl
@[simp, grind =] theorem r_append (x y : Lrn) : r x ++ y = r (x ++ y) := rfl
@[simp, grind =] theorem n_append (x y : Lrn) : n x ++ y = n (x ++ y) := rfl
@[simp, grind =] theorem append_eps (x : Lrn) : x ++ eps = x := by induction x <;> simp [*]

@[simp, grind =] theorem append_assoc (x y z : Lrn) : (x ++ y) ++ z = x ++ (y ++ z) := by
  induction x <;> simp [*]

/-- Left-action prepending a $c$-free prefix `x : Lrn` onto `s : LericoneSeq`. -/
def prepend : Lrn → LericoneSeq → LericoneSeq
  | .eps, s => s
  | .l x, s => .l (x.prepend s)
  | .r x, s => .r (x.prepend s)
  | .n x, s => .n (x.prepend s)

lemma prepend_def (x : Lrn) (s : LericoneSeq) :
    x.prepend s = match x with
      | .eps => s
      | .l y => .l (y.prepend s)
      | .r y => .r (y.prepend s)
      | .n y => .n (y.prepend s) := by cases x <;> rfl

@[simp, grind =] theorem eps_prepend (s : LericoneSeq) : eps.prepend s = s := rfl
@[simp, grind =] theorem l_prepend (x : Lrn) (s : LericoneSeq) :
    (l x).prepend s = .l (x.prepend s) := rfl
@[simp, grind =] theorem r_prepend (x : Lrn) (s : LericoneSeq) :
    (r x).prepend s = .r (x.prepend s) := rfl
@[simp, grind =] theorem n_prepend (x : Lrn) (s : LericoneSeq) :
    (n x).prepend s = .n (x.prepend s) := rfl

@[simp, grind =] theorem prepend_eps (x : Lrn) : x.prepend .eps = x.toLericoneSeq := by
  induction x <;> simp [*]

@[simp, grind =] theorem prepend_c (x : Lrn) : x.prepend .c = x.snocC := by
  induction x <;> simp [*]

@[simp, grind =] theorem prepend_prepend (x y : Lrn) (s : LericoneSeq) :
    x.prepend (y.prepend s) = (x ++ y).prepend s := by induction x <;> simp [*]

@[simp, grind =] theorem prepend_toLericoneSeq (x y : Lrn) :
    x.prepend y.toLericoneSeq = (x ++ y).toLericoneSeq := by induction x <;> simp [*]

@[simp, grind =] theorem prepend_snocC (x y : Lrn) :
    x.prepend y.snocC = (x ++ y).snocC := by induction x <;> simp [*]

@[simp, grind =] theorem isCFree_prepend (x : Lrn) (s : LericoneSeq) :
    (x.prepend s).isCFree = s.isCFree := by induction x <;> simp [*]

/-- Right-end decomposition of `x : Lrn` into `eps` or `y ++ l/r/n`. -/
theorem eq_eps_or_append_symbol (x : Lrn) :
    x = .eps ∨ ∃ y : Lrn, x = y ++ .l .eps ∨ x = y ++ .r .eps ∨ x = y ++ .n .eps := by
  induction x with
  | eps => exact Or.inl rfl
  | l _ ih =>
    rcases ih with rfl | ⟨y, rfl | rfl | rfl⟩
    · exact Or.inr ⟨.eps, Or.inl rfl⟩
    · exact Or.inr ⟨.l y, Or.inl rfl⟩
    · exact Or.inr ⟨.l y, Or.inr (.inl rfl)⟩
    · exact Or.inr ⟨.l y, Or.inr (.inr rfl)⟩
  | r _ ih =>
    rcases ih with rfl | ⟨y, rfl | rfl | rfl⟩
    · exact Or.inr ⟨.eps, Or.inr (.inl rfl)⟩
    · exact Or.inr ⟨.r y, Or.inl rfl⟩
    · exact Or.inr ⟨.r y, Or.inr (.inl rfl)⟩
    · exact Or.inr ⟨.r y, Or.inr (.inr rfl)⟩
  | n _ ih =>
    rcases ih with rfl | ⟨y, rfl | rfl | rfl⟩
    · exact Or.inr ⟨.eps, Or.inr (.inr rfl)⟩
    · exact Or.inr ⟨.n y, Or.inl rfl⟩
    · exact Or.inr ⟨.n y, Or.inr (.inl rfl)⟩
    · exact Or.inr ⟨.n y, Or.inr (.inr rfl)⟩

/-- The $c$-transform $t(\overline{x}) \in \mathsf{LRCN}$ of $\overline{x} \in \mathsf{LRN}$,
mapping $\overline{y}l, \overline{y}r \mapsto \overline{y}c$ and fixing all other sequences. -/
def cTransform : Lrn → LericoneSeq
  | .eps => .eps
  | .l .eps | .r .eps => .c
  | .l x => .l x.cTransform
  | .r x => .r x.cTransform
  | .n x => .n x.cTransform

@[simp, grind =] theorem cTransform_eps : eps.cTransform = .eps := rfl

/-- Left-step recursion $t(l\overline{x}) = c$ if $\overline{x} = \varepsilon$, and
$l t(\overline{x})$ otherwise. -/
theorem cTransform_l (x : Lrn) :
    (l x).cTransform = if x = .eps then .c else .l x.cTransform := by cases x <;> rfl

/-- Left-step recursion $t(r\overline{x}) = c$ if $\overline{x} = \varepsilon$, and
$r t(\overline{x})$ otherwise. -/
theorem cTransform_r (x : Lrn) :
    (r x).cTransform = if x = .eps then .c else .r x.cTransform := by cases x <;> rfl

/-- Left-step recursion $t(n\overline{x}) = n t(\overline{x})$. -/
@[simp, grind =] theorem cTransform_n (x : Lrn) : (n x).cTransform = .n x.cTransform := rfl

@[simp, grind =] theorem cTransform_append_l (y : Lrn) : (y ++ l eps).cTransform = y.snocC := by
  induction y with
  | eps => rfl
  | l z ih => rw [l_append, cTransform_l]; cases z <;> exact congrArg LericoneSeq.l ih
  | r z ih => rw [r_append, cTransform_r]; cases z <;> exact congrArg LericoneSeq.r ih
  | n _ ih => simp [ih]

@[simp, grind =] theorem cTransform_append_r (y : Lrn) : (y ++ r eps).cTransform = y.snocC := by
  induction y with
  | eps => rfl
  | l z ih => rw [l_append, cTransform_l]; cases z <;> exact congrArg LericoneSeq.l ih
  | r z ih => rw [r_append, cTransform_r]; cases z <;> exact congrArg LericoneSeq.r ih
  | n _ ih => simp [ih]

@[simp, grind =] theorem cTransform_append_n (y : Lrn) :
    (y ++ n eps).cTransform = (y ++ n eps).toLericoneSeq := by
  induction y with
  | eps => rfl
  | l z ih => rw [l_append, cTransform_l]; cases z <;> exact congrArg LericoneSeq.l ih
  | r z ih => rw [r_append, cTransform_r]; cases z <;> exact congrArg LericoneSeq.r ih
  | n _ ih => simp [ih]

/-- $t(\overline{x}) = \overline{x}$ if and only if $\overline{x}$ ends in neither $l$ nor $r$. -/
theorem cTransform_eq_toLericoneSeq_iff {x : Lrn} :
    x.cTransform = x.toLericoneSeq ↔ ¬ ∃ y : Lrn, x = y ++ .l .eps ∨ x = y ++ .r .eps := by
  refine ⟨fun h ⟨y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hy with rfl | rfl <;> [rw [cTransform_append_l] at h; rw [cTransform_append_r] at h]
    · exact toLericoneSeq_ne_snocC _ y h.symm
    · exact toLericoneSeq_ne_snocC _ y h.symm
  · rcases eq_eps_or_append_symbol x with rfl | ⟨y, rfl | rfl | rfl⟩
    · rfl
    · exact absurd ⟨y, Or.inl rfl⟩ h
    · exact absurd ⟨y, Or.inr rfl⟩ h
    · exact cTransform_append_n y

@[simp, grind =] theorem cTransform_eq_eps_iff {x : Lrn} : x.cTransform = .eps ↔ x = .eps := by
  cases x with
  | eps | n _ => simp
  | l _ => rw [cTransform_l]; split_ifs <;> simp
  | r _ => rw [cTransform_r]; split_ifs <;> simp

end Lrn

/-! ### Decomposition of `LericoneSeq` and Equivalence with `Lrn ⊕ Lrn` -/

namespace LericoneSeq

/-- Extracts $\overline{x} \in \mathsf{LRN}$ when $s = \overline{x}c$, or `none` if $s$ is
$c$-free. -/
def dropTrailingC? : LericoneSeq → Option Lrn
  | .eps => none
  | .c => some .eps
  | .l s => s.dropTrailingC?.map .l
  | .r s => s.dropTrailingC?.map .r
  | .n s => s.dropTrailingC?.map .n

@[simp, grind =] theorem dropTrailingC?_eps : eps.dropTrailingC? = none := rfl
@[simp, grind =] theorem dropTrailingC?_c : c.dropTrailingC? = some .eps := rfl
@[simp, grind =] theorem dropTrailingC?_l (s : LericoneSeq) :
    (l s).dropTrailingC? = s.dropTrailingC?.map .l := rfl
@[simp, grind =] theorem dropTrailingC?_r (s : LericoneSeq) :
    (r s).dropTrailingC? = s.dropTrailingC?.map .r := rfl
@[simp, grind =] theorem dropTrailingC?_n (s : LericoneSeq) :
    (n s).dropTrailingC? = s.dropTrailingC?.map .n := rfl

@[simp, grind =] theorem dropTrailingC?_snocC (x : Lrn) : x.snocC.dropTrailingC? = some x := by
  induction x <;> simp [*]

@[simp, grind =] theorem dropTrailingC?_toLericoneSeq (x : Lrn) :
    x.toLericoneSeq.dropTrailingC? = none := by induction x <;> simp [*]

/-- Underlying $\{l, r, n\}$ prefix of a lericone sequence obtained by dropping any terminal `c`. -/
def toLrn : LericoneSeq → Lrn
  | .eps | .c => .eps
  | .l s => .l s.toLrn
  | .r s => .r s.toLrn
  | .n s => .n s.toLrn

@[simp, grind =] theorem toLrn_eps : eps.toLrn = .eps := rfl
@[simp, grind =] theorem toLrn_c : c.toLrn = .eps := rfl
@[simp, grind =] theorem toLrn_l (s : LericoneSeq) : (l s).toLrn = .l s.toLrn := rfl
@[simp, grind =] theorem toLrn_r (s : LericoneSeq) : (r s).toLrn = .r s.toLrn := rfl
@[simp, grind =] theorem toLrn_n (s : LericoneSeq) : (n s).toLrn = .n s.toLrn := rfl

@[simp, grind =] theorem toLrn_toLericoneSeq (x : Lrn) : x.toLericoneSeq.toLrn = x := by
  induction x <;> simp [*]

@[simp, grind =] theorem toLrn_snocC (x : Lrn) : x.snocC.toLrn = x := by
  induction x <;> simp [*]

/-- Every $c$-free lericone sequence equals `s.toLrn.toLericoneSeq`. -/
theorem eq_toLericoneSeq_toLrn_of_isCFree {s : LericoneSeq} (hs : s.isCFree = true) :
    s = s.toLrn.toLericoneSeq := by
  induction s with
  | eps => rfl
  | c => simp at hs
  | l _ ih => exact congrArg l (ih hs)
  | r _ ih => exact congrArg r (ih hs)
  | n _ ih => exact congrArg n (ih hs)

/-- Every lericone sequence containing `c` equals `s.toLrn.snocC`. -/
theorem eq_snocC_toLrn_of_isCFree_eq_false {s : LericoneSeq} (hs : s.isCFree = false) :
    s = s.toLrn.snocC := by
  induction s with
  | eps => simp at hs
  | c => rfl
  | l _ ih => exact congrArg l (ih hs)
  | r _ ih => exact congrArg r (ih hs)
  | n _ ih => exact congrArg n (ih hs)

@[simp, grind =] theorem dropTrailingC?_eq_some_iff {s : LericoneSeq} {x : Lrn} :
    s.dropTrailingC? = some x ↔ s = x.snocC := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dropTrailingC?_snocC x⟩
  cases hs : s.isCFree
  · rw [eq_snocC_toLrn_of_isCFree_eq_false hs] at h ⊢
    rw [dropTrailingC?_snocC, Option.some.injEq] at h
    rw [h]
  · rw [eq_toLericoneSeq_toLrn_of_isCFree hs, dropTrailingC?_toLericoneSeq] at h
    cases h

@[simp, grind =] theorem dropTrailingC?_eq_none_iff {s : LericoneSeq} :
    s.dropTrailingC? = none ↔ s.isCFree = true := by
  cases hs : s.isCFree
  · rw [eq_snocC_toLrn_of_isCFree_eq_false hs, dropTrailingC?_snocC]; simp
  · rw [eq_toLericoneSeq_toLrn_of_isCFree hs, dropTrailingC?_toLericoneSeq]; simp

/-- Every lericone sequence in $\mathsf{LRCN}$ is either $c$-free or of the form $\overline{x}c$. -/
theorem eq_toLericoneSeq_or_eq_snocC (s : LericoneSeq) :
    (∃ x : Lrn, s = x.toLericoneSeq) ∨ (∃ x : Lrn, s = x.snocC) := by
  cases hs : s.isCFree
  · exact Or.inr ⟨s.toLrn, eq_snocC_toLrn_of_isCFree_eq_false hs⟩
  · exact Or.inl ⟨s.toLrn, eq_toLericoneSeq_toLrn_of_isCFree hs⟩

/-- Canonical equivalence $\mathsf{LRN} \oplus \mathsf{LRN} \simeq \mathsf{LRCN}$. -/
def sumEquiv : Lrn ⊕ Lrn ≃ LericoneSeq where
  toFun
    | .inl x => x.toLericoneSeq
    | .inr x => x.snocC
  invFun s := if s.isCFree then .inl s.toLrn else .inr s.toLrn
  left_inv
    | .inl _ => by simp
    | .inr _ => by simp
  right_inv s := by
    cases hs : s.isCFree
    · simp [hs, (eq_snocC_toLrn_of_isCFree_eq_false hs).symm]
    · simp [hs, (eq_toLericoneSeq_toLrn_of_isCFree hs).symm]

@[simp, grind =] theorem sumEquiv_apply_inl (x : Lrn) : sumEquiv (.inl x) = x.toLericoneSeq := rfl
@[simp, grind =] theorem sumEquiv_apply_inr (x : Lrn) : sumEquiv (.inr x) = x.snocC := rfl
@[simp, grind =] theorem sumEquiv_symm_toLericoneSeq (x : Lrn) :
    sumEquiv.symm x.toLericoneSeq = .inl x := sumEquiv.symm_apply_eq.mpr rfl
@[simp, grind =] theorem sumEquiv_symm_snocC (x : Lrn) :
    sumEquiv.symm x.snocC = .inr x := sumEquiv.symm_apply_eq.mpr rfl

end LericoneSeq

end Papers.arxiv_2409_08942
