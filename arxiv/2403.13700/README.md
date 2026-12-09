# Taming Differentiable Logics with Coq Formalisation (`arXiv:2403.13700`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Reynald Affeldt, Alessandro Bruni, Ekaterina Komendantskaya,
Natalia Ślusarz, and Kathrin Stark, *"Taming Differentiable Logics with Coq Formalisation"*
(`arXiv:2403.13700`, ITP 2024).

## Source & Attribution

- **Title**: *Taming Differentiable Logics with Coq Formalisation*
- **Author(s)**: Reynald Affeldt, Alessandro Bruni, Ekaterina Komendantskaya, Natalia Ślusarz, Kathrin Stark
- **Copyright**: Copyright © 2024 Reynald Affeldt, Alessandro Bruni, Ekaterina Komendantskaya, Natalia Ślusarz, Kathrin Stark
- **Source**: https://arxiv.org/abs/2403.13700 (`arXiv:2403.13700v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the entire mathematical and mechanized development of `arXiv:2403.13700`:

1. **Dependently typed LDL syntax & semantics** (Figures 1–4, Sections 2–3): An indexed mutual
   inductive encoding (`Expr` / `ExprList`) parameterized by the `Flag` (`defined | undefined`)
   controlling availability of negation, together with Boolean, real, and extended-real (`EReal`)
   interpretation frameworks and the running `ε`-`δ`-robustness example (Examples 1, 3, and 5).
2. **All 6 differentiable logics & all 36 cells of Table 2** (Sections 2.2–2.3 and 4): Complete
   positive and negative theorems for negation availability, idempotence, commutativity,
   associativity, soundness, and shadow-lifting across Gödel, Łukasiewicz, Yager (`0 < p`),
   Product, DL2 (both real-valued and extended-real), and STL (both real-valued and extended-real).
3. **Differentiability, L'Hôpital's rule, and shadow-lifting** (Section 5): Partial derivatives
   `partialDeriv`, `ShadowLifting` (`p > 0`, matching the Coq definition) and `ShadowLiftingOn`
   (`p ∈ D, p ≠ 0`, matching Definition 3), L'Hôpital's rule via Mathlib, exact partial-derivative
   theorems for DL2, Product, and both branches (`a_min < 0` and `a_min > 0`) as well as the full
   piecewise conjunction of STL at every `p ≠ 0`, negative shadow-lifting disproofs for Gödel,
   Łukasiewicz, and Yager for every arity `M + 2 ≥ 2`, and Varnai et al.'s impossibility trade-off.

## Formalized Results

All public declarations live under `namespace Papers.arxiv_2403_13700`.

| Paper item | Source location | Lean declaration(s) |
| --- | --- | --- |
| LDL types & expressions (Figs. 1–2) | `main.tex:539-571`, `960-981` | `Flag`, `LDLType`, `Comparison`, `Expr`, `ExprList`, `ExprList.equivList` |
| Type & formula interpretations (Sec. 3.2) | `main.tex:983-1091` | `TypeTranslation`, `BoolTypeTranslation`, `ERealTypeTranslation`, `evalBool`, `evalReal`, `evalEReal` |
| Dependent induction on Boolean exprs | `main.tex:1205-1208` | `Expr.boolDefRec`, `Expr.boolUndefRec`, `Expr.boolRec` |
| Running example `ε`-`δ`-robustness (Ex. 1, 3, 5) | `main.tex:440-456`, `510-527`, `1093-1109` | `ldlNormInfty`, `ldlVecSub`, `epsDeltaRobust`, `evalBoolFormula_epsDeltaRobust_eq_true`, `evalSTLFormula_epsDeltaRobust` |
| Definition 1 (Soundness) | `main.tex:740-747` | `IsSound`, `isSound_iff` |
| Definition 2 (Comm., Idemp., Assoc.) | `main.tex:761-775` | `IsCommutativeAnd`/`Or`, `IsIdempotentAnd`/`Or`, `IsAssociativeAnd`/`Or`, `IsCommutativeAnd.of_equiv_perm` |
| Definition 3 (Shadow-lifting) | `main.tex:791-803`, `1279-1318` | `errVec`, `constVec`, `partialDeriv`, `ShadowLifting`, `ShadowLiftingOn` |
| **Gödel** (Tables 1–2) | `main.tex:660-715`, `822` | `evalGodelFormula`, `evalGodelFormula_mem_Icc`, `godel_idempotent_and`/`or`, `godel_commutative_and`/`or`, `godel_associative_and`/`or`, `godel_soundness`, `godel_not_shadowlifting` |
| **Łukasiewicz** (Tables 1–2) | `main.tex:660-715`, `825` | `evalLukasiewiczFormula`, `evalLukasiewiczFormula_mem_Icc`, `lukasiewicz_not_idempotent_and`/`or`, `lukasiewicz_commutative_and`/`or`, `lukasiewicz_associative_and`/`or`, `lukasiewicz_not_sound`, `lukasiewicz_not_shadowlifting` |
| **Yager** (`0 < p`, Tables 1–2, Sec. 4.1) | `main.tex:660-715`, `827`, `1132-1134` | `evalYagerFormula`, `evalYagerFormula_mem_Icc`, `yager_not_idempotent_and`/`or`, `yager_commutative_and`/`or`, `yager_associative_and`/`or`, `yager_not_sound`, `yager_not_shadowlifting` |
| **Product** (Tables 1–2, Sec. 5.2) | `main.tex:660-715`, `830`, `1338-1348` | `evalProductFormula`, `evalProductFormula_mem_Icc`, `product_not_idempotent_and`/`or`, `product_commutative_and`/`or`, `product_associative_and`/`or`, `product_soundness`, `shadowlifting_product_and_eq`, `shadowlifting_product` |
| **DL2** real & `EReal` (Tables 1–2, Sec. 4, 5.2) | `main.tex:660-715`, `833`, `1124-1127`, `1221-1235`, `1321-1337` | `evalDL2Formula`, `evalDL2ERealFormula`, `dl2_not_idempotent_and`/`or`, `dl2_commutative_and`/`or`, `dl2_associative_and`/`or`, `dl2_soundness`, `dl2_soundness_interval`, `dl2_ereal_soundness`, `shadowlifting_dl2_and_eq`, `shadowlifting_dl2`, `shadowlifting_dl2_on_Iic` |
| **STL** real & `EReal` (Figs. 3–4, Tables 1–2, Sec. 4.2, 5.4) | `main.tex:660-715`, `838`, `1014-1089`, `1160-1243`, `1390-1488` | `evalSTLFormula`, `evalSTLERealFormula`, `stl_idempotent_and`/`or`, `stl_commutative_and`/`or`, `stl_not_associative_and`/`or`, `stl_nary_inversion_and_true`, `stl_soundness`, `stl_not_sound_with_neg`, `stl_ereal_soundness`, `stl_ereal_finite_of_hasNoBoolOrEmpty`, `hasNoBoolOrEmpty_epsDeltaRobust`, `shadowlifting_stl_and_lt0_cvg_at_left`/`right`, `shadowlifting_stl_and_lt0`, `shadowlifting_stl_and_gt0`, `shadowlifting_stl_and_eq`, `shadowlifting_stl`, `shadowlifting_stl_on_univ` |
| L'Hôpital's rule (Sec. 5.3) | `main.tex:1357-1388` | `lhopital_right`, `lhopital_left`, `lhopital_right_punctured`, `lhopital_left_punctured`, `lhopital_prose_counterexample` |
| Varnai et al. trade-off | `main.tex:882-883` | `no_fderiv_idempotent_assoc_shadowLifting` |

## Formalization Notes

During formalization of `arXiv:2403.13700`, two minor discrepancies were identified in the compiled
source (`main.tex`), each resolved with a compiling counterexample theorem under standard Lean
axioms together with its sharp repair and full downstream proofs:

1. **Table 1 fuzzy `≤` comparison scaling (`main.tex:677`, `arXiv:2403.13700`)**: Table 1 defines
   fuzzy equality using an absolute value in the denominator, `1 - |(x - y) / (x + y)|`
   (`main.tex:671`), whereas the printed formula for fuzzy inequality `x ≤ y` at `main.tex:677`
   omits absolute value on `x + y`: `max(1 - max((x - y) / (x + y), 0), 0)` (`fuzzyLeLiteral`).
   When `x + y < 0`, this un-repaired formula reverses the sign of the quotient and breaks soundness
   for both Gödel and Product logics in both directions:
   - `godel_literal_not_sound`: `(-1) ≤ (-2)` evaluates to `1 = ⟦True⟧_G`, although `-1 ≤ -2` is
     false (`fuzzyLeLiteral_neg_one_neg_two`).
   - `product_literal_not_sound`: `(-2) ≤ 1` evaluates to `0 = ⟦False⟧_P`, although `-2 ≤ 1` is
     true (`fuzzyLeLiteral_neg_two_one`).
   
   Replacing the denominator `x + y` by `|x + y|` (`fuzzyLe`) agrees identically with Table 1
   whenever `x + y ≥ 0` and restores the `[0, 1]` invariant and full soundness for Gödel
   (`godel_soundness`) and Product (`product_soundness`) over all of `ℝ²`.

2. **Section 5.3 prose statement of L'Hôpital's rule (`main.tex:1357-1363`, `arXiv:2403.13700`)**:
   The informal theorem at `main.tex:1357-1363` assumes that `f` and `g` are differentiable on an
   open interval `U` "except possibly at one point `a`", with `f(a) = g(a) = 0`, without stating
   continuity of `f` and `g` at `a`. (The accompanying Coq lemma `lhopital_right` at
   `main.tex:1375-1384` avoids this by assuming differentiability on all of `U`, including `a`.)
   Without continuity at `a`, a removable jump discontinuity violates the conclusion:
   `lhopital_prose_counterexample` constructs `f(x) = if x = 0 then 0 else 1`, `g(x) = x` on
   `U = (-1, 1)` at `a = 0`, where `f(0) = g(0) = 0`, `f'(x) / g'(x) = 0 → 0`, yet `f(x) / g(x) = 1 / x`
   diverges as `x → 0⁺`. We formalize both the exact Coq theorem (`lhopital_right`, `lhopital_left`)
   and the repaired punctured-differentiability theorem assuming `ContinuousAt f a` and
   `ContinuousAt g a` (`lhopital_right_punctured`, `lhopital_left_punctured`).

## Modules

- `Papers/arxiv_2403_13700.lean`: Package entrypoint re-exporting all modules below.
- `Papers/arxiv_2403_13700/Syntax.lean`: LDL syntax (`Expr`/`ExprList`), generic evaluators,
  Definitions 1–2, and the `ε`-`δ`-robustness example.
- `Papers/arxiv_2403_13700/Fuzzy.lean`: Gödel, Łukasiewicz, Yager, and Product logics (Table 1 and
  Table 2) plus Table 1 literal-`≤` disproofs.
- `Papers/arxiv_2403_13700/DL2.lean`: Real-valued and extended-real DL2 semantics, algebraic
  properties, and soundness.
- `Papers/arxiv_2403_13700/STL.lean`: Real-valued and extended-real STL semantics, algebraic
  properties, `n`-ary inversion lemmas, soundness, negation counterexample, and finiteness.
- `Papers/arxiv_2403_13700/ShadowLifting.lean`: Partial derivatives, L'Hôpital's rule,
  shadow-lifting proofs and disproofs across all 6 DLs, and Varnai et al.'s impossibility theorem.

## Related formalizations

- **Original Rocq/Coq formalization (Reynald Affeldt, Alessandro Bruni, Ekaterina Komendantskaya et al.)** — Original Rocq/Coq formalization described in arXiv:2403.13700; this Lean 4 package is an independent AI-generated formalization from the paper.
