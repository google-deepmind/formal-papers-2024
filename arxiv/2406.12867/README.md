# Classification of Quasi-Affine Generalized Dynkin Diagrams with Rank 3 and Rank 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhengtang Tan and Shouchuan Zhang, *"Classification of quasi-affine Generalized Dynkin Diagrams with Rank 3 and Rank 2"*, `arXiv:2406.12867v1` ([arXiv:2406.12867](https://arxiv.org/abs/2406.12867)).

## Source & Attribution

- **Title:** Classification of quasi-affine Generalized Dynkin Diagrams with Rank 3 and Rank 2
- **Authors:** Zhengtang Tan, Shouchuan Zhang
- **Original Source:** [https://arxiv.org/abs/2406.12867](https://arxiv.org/abs/2406.12867) (`arXiv:2406.12867v1`, submitted 2024-04-10, announced 2024-06-21, `math.QA`)
- **Copyright:** Original paper copyright (c) 2024 the author(s)
- **Source License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty & Endorsement Disclaimer:** Adapted (AI-generated Lean 4 formalization) from the original paper above. Provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code). Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4, including sharp repairs and counterexample witnesses documented under `## Formalization Notes` below; no endorsement by the original authors is implied.
- **Formalization License:** Apache-2.0 (see [`formalization.yaml`](formalization.yaml))

## Overview & Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2406_12867` with zero `sorry`s, built on canonical reusable carriers and classification infrastructure in `PaperLib`.

> **Section & Theorem Numbering Note:** In the arXiv source (`main.tex` line 43), `%\addtocounter{section}{-1}` is commented out, so the compiled arXiv PDF numbers the five sections as **Sections 1–5** (`Lemma 2.1`, `Theorem 3.1`, `Proposition 4.1`, `Lemma 4.2`, `Theorem 4.3`, `Section 5 Appendix`). This README uses the compiled PDF numbering throughout; Lean declaration names retain 0-indexed prefixes (`section0_*`, `section1_*`, `section2_*`, `prop_3_1_*`, `lemma_3_2_*`, `theorem_3_3_*`, `remark_3_3_*`) reflecting the commented TeX counter intent.

### Paper Modules

- [`Defs.lean`](Papers/arxiv_2406_12867/Defs.lean): Primitive roots `IsPrimRoot` (`R_m`), multiplicative order `elemOrder`, rank-`n` GDD constructors (`mkGDD1`, `mkGDD2`, `mkChainGDD3`, `mkCycleGDD3`, `chainAttachRightGDD`, `chainAttachForkGDD`, `simpleChainC`), simple-chain failure predicates, Classical Types 1–7, Table 1 / Table 2 / Table C predicates, and the sporadic order triple set `SporadicOrderOmega` ($\Omega$).
- [`Prelims.lean`](Papers/arxiv_2406_12867/Prelims.lean): Section 1 multiplicative-order lemmas, simple-chain parameter/example identities ($j=0$, $j=n$, $n=1$), Wu–Zhang–Zhang braided Lie algebra equivalence, classical/exceptional dichotomy, rank-2/rank-3 quasi-affine characterizations, and `section0_nonvacuity_witness`.
- [`Part1_ClassicalGDD.lean`](Papers/arxiv_2406_12867/Part1_ClassicalGDD.lean): Section 2 (`Lemma 2.1`) proving `IsClassicalGDD D ↔ IsClassicalType1To7GDD D` under standard Lean axioms alone, individual Table C embeddings for Types 1–7, closure under connected vertex omission, `not_isClassicalGDD_type4_at_one`, and `section1_nonvacuity_witness`.
- [`Part2_Rank3.lean`](Papers/arxiv_2406_12867/Part2_Rank3.lean): Section 3 (`Theorem 3.1`) proving 39-seed completeness (`isRankTwoTableA1GDD_iff_isSection2Rank2Seed`), rank-3 chain/cycle gluing characterizations for GDDs, Nichols algebras, and braided Lie algebras (`mainrank3_gluing_iff_not_isArithmetic`, `mainrank3_repaired_iff`, `mainrank3_nichols_and_braidedLie_repaired_iff`), `section2_standing_hypotheses_nonvacuous`, unconditional counterexample disproofs for printed items `T7.2.3`, `T7.3.3`, `T7.3.11`, `T2.2.1`, and `T7.1.6`, and repaired gluing, quasi-affine equivalence, and non-vacuity witness theorems for `IsRepairedT7_3_3` and `IsRepairedT7_3_11`.
- [`Part3_Rank2SporadicAndClassical.lean`](Papers/arxiv_2406_12867/Part3_Rank2SporadicAndClassical.lean): Rank-2 isomorphism invariance of `gddOrder2` and simple-chain failure counts, rank-2 Classical Type reductions, and order-triple lemmas for the 30 sporadic Table 1 diagrams.
- [`Part3_Rank2SimpleChainArith.lean`](Papers/arxiv_2406_12867/Part3_Rank2SimpleChainArith.lean): Unconditional Weyl-groupoid arithmeticity proof (`IsSimpleChainGDD.isArithmeticGDD_fin2`, `IsClassicalType7GDD.isArithmeticGDD_fin2_standard`) under standard Lean axioms alone.
- [`Part3_Appendix.lean`](Papers/arxiv_2406_12867/Part3_Appendix.lean): Section 5 (`Appendix`) single-vertex omission classifications for all 26 linear-chain and 3-cycle entries across Table 2 Rows 7, 9, 13, 15, 16, 17, and 18, proved under standard Lean axioms alone.
- [`Part3_Rank2AndAppendix.lean`](Papers/arxiv_2406_12867/Part3_Rank2AndAppendix.lean): Section 4 (`Proposition 4.1`, `Lemma 4.2`, `Theorem 4.3`, and `Remark`) covering exact realization of `SporadicOrderOmega`, unconditional disproofs of literal omissions/collisions, and repaired rank-2 classifications for GDDs, Nichols algebras, and braided Lie algebras.
- [`Synthesis.lean`](Papers/arxiv_2406_12867/Synthesis.lean): Top-level synthesis re-exporting and bridging Section 5 vertex omissions to Section 2 classicality and Section 3 seeds, unified rank-2/rank-3 classification (`quasiAffine_rank2_and_rank3_classification`), joint non-vacuity witness (`paper_nonvacuity_witnesses`), and disproof summary (`paper_source_disproof_summary`).

### Reusable `PaperLib` Infrastructure

- `PaperLib.RepresentationTheory.NicholsAlgebra.GeneralizedDynkinDiagram`
- `PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem`
- `PaperLib.RepresentationTheory.NicholsAlgebra.HeckenbergerClassification`
- `Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.ChainExtensions`
- `Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.ClassicalSubdiagrams`
- `Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.RankThreeGluing`
- `Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.SimpleChainOrder`
- `PaperLib.Algebra.QuantumGroup.BraidedLieAlgebra`

## Coverage Matrix

| Source Item (compiled PDF / `main.tex`) | Lean Formalization (`Papers.arxiv_2406_12867`) |
| --- | --- |
| Abstract (`L45`) | `quasiAffine_rank2_and_rank3_classification` |
| Section 1 defs & notation (`L67–95, 161–173`) | `GDD`, `IsLabelledChainGDD`, `IsSimpleChainGDD`, `simpleChainC`, `IsClassicalGDD`, `IsExceptionalGDD`, `IsQuasiAffineGDD`, `IsQuasiAffineBraiding` |
| Section 1 simple-chain examples ($j=0$, $j=n$, $n=1$, `L96–162`) | `simpleChainC_empty_*`, `simpleChainC_univ_*`, `simpleChainC_one_eq_mkGDD1`, `section0_nonvacuity_witness` |
| Section 1 Wu–Zhang–Zhang & quasi-affine criteria (`L56–58, 164–173`) | `nicholsBraidedLie_finite_iff_isArithmeticGDD`, `isClassicalGDD_or_isExceptionalGDD`, `quasiAffineBraiding_infinite_and_proper_sub_finite`, `isQuasiAffineGDD_rank2_iff`, `isQuasiAffineGDD_rank3_iff` |
| Section 2, Lemma 2.1 (`L195–432`) | `isClassicalGDD_iff_isClassicalType1To7GDD`, `IsClassicalType1GDD.isClassicalGDD`–`IsClassicalType7GDD.isClassicalGDD`, `not_isClassicalGDD_type4_at_one`, `section1_nonvacuity_witness` |
| Section 3, 39 rank-2 seeds (`L452–79133`) | `isRankTwoTableA1GDD_iff_isSection2Rank2Seed` |
| Section 3, Theorem 3.1 (`L441–79133` and proof) | `mainrank3_gluing_iff_not_isArithmetic`, `mainrank3_repaired_iff`, `mainrank3_nichols_and_braidedLie_gluing_iff`, `mainrank3_nichols_and_braidedLie_repaired_iff`, `disproof_printed_T7_2_3`, `disproof_printed_T7_3_3`, `repaired_T7_3_3_isSection2GluedChain`, `repaired_T7_3_3_isQuasiAffineGDD_iff`, `repaired_T7_3_3_nonvacuous_quasiAffine`, `disproof_printed_T7_3_11`, `repaired_T7_3_11_subset_T7_3_12`, `repaired_T7_3_11_isSection2GluedCycle`, `repaired_T7_3_11_isQuasiAffineGDD_iff`, `repaired_T7_3_11_nonvacuous_quasiAffine`, `disproof_printed_T2_2_1`, `printed_T7_1_6_empty`, `disproof_literal_mainrank3_sufficiency`, `section2_standing_hypotheses_nonvacuous` |
| Section 4, order & set $\Omega$ | `gddOrder2`, `SporadicOrderOmega`, `sporadicOrderOmega_eq_setOf_isTableA1SporadicRow` |
| Section 4, Proposition 4.1 | `prop_3_1_literal_disproof`, `prop_3_1_isQuasiAffineGDD_iff_not_isArithmeticGDD`, `prop_3_1_nonvacuity_witness`, `prop_3_1_nichols_and_lie_iff` |
| Section 4, Lemma 4.2 | `lemma_3_2_literal_without_standing_disproof`, `lemma_3_2_isQuasiAffineGDD_of_two_simpleChain_failures` |
| Section 4, Theorem 4.3 & Remark | `theorem_3_3_i_3_printed_exponent_disproof`, `theorem_3_3_i_classical_collision_disproof`, `theorem_3_3_iii_literal_omission_disproof`, `theorem_3_3_iii_when_prod_eq_one_iff`, `remark_3_3_one_simpleChain_failure_iff`, `theorem_3_3_mainrank2_repaired`, `mainrank2_nichols_and_braidedLie_classification` |
| Section 5, Appendix chains | `appendix_row7_gdd1_omit`–`appendix_row18_gdd2_omit` (22 chain theorems) |
| Section 5, Appendix cycles | `appendix_cycle_row7_gdd3_omit`, `appendix_cycle_row16_gdd3_omit`, `appendix_cycle_row17_gdd8_omit`, `appendix_cycle_row17_gdd3_omit` (4 cycle theorems) |
| Cross-section synthesis | `isSection2Rank2Seed_of_classical_or_row6_or_row11`, `appendix_omitted_rank2_isSection2Rank2Seed_examples`, `paper_nonvacuity_witnesses`, `paper_source_disproof_summary` |

## Formalization Notes

During formal verification of `main.tex` (`arXiv:2406.12867v1`), several typographical slips and local statement discrepancies in the source text were identified, formalized as explicit standard-Lean-axioms counterexample theorems in `Papers.arxiv_2406_12867`, and sharply repaired:

1. **Section 1 standing parameter convention (`main.tex:183` vs. `main.tex:57,170`):** `main.tex:183` prints `"fixed parameter q \in R_3"` where `main.tex:57` and `main.tex:170` require finite multiplicative order and non-unity vertex labels (`q_{ii} \neq 1`). The formalization states finite multiplicative order (`IsOfFinOrder`) and explicit non-unity `D.vertexLabel i ≠ 1` hypotheses directly in theorem statements.
2. **Section 2, Lemma 2.1 (`main.tex:320,432`):**
   - `Type 4` (`main.tex:320`) states `q^3 = 1` without excluding `q = 1`. At `q = 1`, `chainAttachRightGDD n (-1) S (-1) 1` is connected but has right-endpoint vertex label `1`, so it is neither classical nor arithmetic (`Papers.arxiv_2406_12867.not_isClassicalGDD_type4_at_one`). `IsClassicalType4GDD` uses `IsPrimRoot 3 q` (`q ∈ R_3`).
   - In the proof (`main.tex:432`), the second sentence under `Type 6` prints `"Type 1 is classical by GDD 3 of Row 9"` instead of `"Type 6"`; `Papers.arxiv_2406_12867.IsClassicalType6GDD.isClassicalGDD` proves the intended Type 6 embedding.
3. **Section 3, Theorem 3.1 (`main.tex:441–79133` and proof):**
   - **Compact gluing-minus-Table-2 representation vs. the 2,316-diagram case catalog:** In `main.tex` (L441–79133), Theorem 3.1 attempts to enumerate all rank-3 quasi-affine GDDs case-by-case across 2,316 explicitly drawn chains and triangles formed by gluing the 39 canonical rank-2 arithmetic seeds (`IsSection2Rank2Seed`: 1 Row 6 + 1 Row 11 + 30 sporadic + 7 classical) and removing rank-3 Table 2 exceptions. Because the printed 2,316-diagram catalog contains literal sufficiency errors (proved unconditionally below), `mainrank3_repaired_iff` and `mainrank3_nichols_and_braidedLie_repaired_iff` formalize Theorem 3.1 via the mathematically equivalent compact criterion `(IsSection2GluedChain D ∨ IsSection2GluedCycle D) ∧ ¬ IsRankThreeTableA2GDD D` (together with `mainrank3_gluing_iff_not_isArithmetic` and 39-seed completeness `isRankTwoTableA1GDD_iff_isSection2Rank2Seed`), rather than enumerating the 2,316 printed TikZ cases individually.
   - `T7.2.3` (`main.tex:78053–78079`) lists `[q] —(q⁻¹)— [-1] —(μ⁻¹)— [μ]` (`μ ≠ 1, q^2 ≠ 1`, printed with `except case: μ ≠ q`). For **every** parameter pair `(q, μ)` with `μ ≠ 1` and `q^2 ≠ 1` (either the 14-root $D(2,1;\alpha)$ system when `q * μ ≠ 1` or a rank-3 simple chain when `q * μ = 1`), the diagram is arithmetic and never quasi-affine (`t7_2_3_always_arithmetic`, `printed_T7_2_3_never_quasiAffine`, `disproof_printed_T7_2_3`).
   - `T7.3.3` (`main.tex:78780–78809`) omits Cases 4 (`μ⁻¹ = q`) and 5 (`q^2 = μ⁻¹`) appearing in the proof of Theorem 3.1; `disproof_printed_T7_3_3` gives the `q = exp(2πi/5), μ = q⁻¹` simple-chain counterexample over `ℂ`, while `IsRepairedT7_3_3`, `repaired_T7_3_3_isSection2GluedChain`, `repaired_T7_3_3_isQuasiAffineGDD_iff`, and `repaired_T7_3_3_nonvacuous_quasiAffine` restore Cases 4 and 5, prove seed gluing and Table-2 quasi-affine equivalence, and exhibit an explicit quasi-affine witness over `ℚ`.
   - `T7.3.11` (`main.tex:79065–79096`) omits `λ * μ * q ≠ 1` (present on `T7.3.12`); `disproof_printed_T7_3_11` gives the `q = exp(2πi/5), μ = -1, λ = -q⁻¹` $D(2,1;\alpha)$-triangle counterexample, while `IsRepairedT7_3_11`, `repaired_T7_3_11_subset_T7_3_12`, `repaired_T7_3_11_isSection2GluedCycle`, `repaired_T7_3_11_isQuasiAffineGDD_iff`, and `repaired_T7_3_11_nonvacuous_quasiAffine` embed the repaired family into `T7.3.12`, prove seed-cycle gluing and Table-2 quasi-affine equivalence, and exhibit an explicit quasi-affine witness over `ℚ`.
   - `T2.2.1` (`main.tex:76152–76178`) omits `q^2 ≠ 1`; at `q = -1` the edge label becomes `1` (`disproof_printed_T2_2_1`).
   - `T7.1.6` (`main.tex:77212–77236`) prints the contradictory conjunction `-1 = q` and `-1 ≠ q` (`printed_T7_1_6_empty`).
   - Headline sufficiency refutation and repaired classification are given in `disproof_literal_mainrank3_sufficiency`, `mainrank3_repaired_iff`, and `mainrank3_nichols_and_braidedLie_repaired_iff`.
4. **Section 4, Proposition 4.1, Lemma 4.2, Theorem 4.3, and Remark:**
   - Proposition 4.1 and Lemma 4.2 rely implicitly on the Section 1 hypotheses `q_{ii} ≠ 1` and connectedness (`prop_3_1_literal_disproof`, `lemma_3_2_literal_without_standing_disproof`); `prop_3_1_isQuasiAffineGDD_iff_not_isArithmeticGDD` and `lemma_3_2_isQuasiAffineGDD_of_two_simpleChain_failures` state those hypotheses explicitly.
   - In Theorem 4.3 `(i)(3)`, GDD 4 of Row 8 prints vertex label `-q^2` (order `3`, yielding order triple `(3, 12, 2)`) instead of `-q^3` (order `4`, matching the `(4, 12, 2)` header and `main.tex:88026`); `theorem_3_3_i_3_printed_exponent_disproof` verifies this over `CyclotomicField 12 ℚ`, and `IsRow8GDD4` uses `-q^3`.
   - In Theorem 4.3 `(i)`, **7** order triples in $\Omega$ (producing **8** classical exclusions across Classical Types 2 and 7, since `(5, 5, 2)` collides with both Type 2 and Type 7) also occur among Classical Types 2 and 7 (e.g., `(5, 5, 2)` via `[ζ] —(ζ⁻¹)— [-1]` for `ζ ∈ R_5`, proved in `theorem_3_3_i_classical_collision_disproof`); `IsRepairedMainRank2CaseOne` restores all eight classical exclusions.
   - In Theorem 4.3 `(iii)` (cf. the Remark following Theorem 4.3), the literal statement requires $q_{22} \widetilde{q}_{12} = 1$ at the holding vertex, omitting the $q_{22} = -1$ factor of $(q_{22} \widetilde{q}_{12} - 1)(q_{22} + 1) = 0$; `theorem_3_3_iii_literal_omission_disproof` disproves the literal $q_{22} \widetilde{q}_{12} = 1$ requirement on `[3] —(1/2)— [-1]` over `ℚ`, `theorem_3_3_iii_when_prod_eq_one_iff` confirms exactness in the $q_{22} \widetilde{q}_{12} = 1$ regime, and `remark_3_3_one_simpleChain_failure_iff` / `theorem_3_3_mainrank2_repaired` establish the complete repaired classification.
5. **Section 5, Appendix:**
   - For Row 16, GDD 1, `q = ζ` matches a `ζ ∈ R_6` convention whereas the neighboring Row 16 entries fix `ξ = ζ ∈ R_3` (`q = -ζ ∈ R_6`), proved consistently in `appendix_row16_gdd1_omit`.
   - For Row 17, GDD 7, the second sentence prints `"Omitting 3 in GDD 6 of Row 17 is Type 7"` as a typographical slip for `"GDD 7"` (immediately following GDD 6); `appendix_row17_gdd7_omit` formalizes GDD 7.
6. **Axioms & `PaperLib` Classification Dependencies:** Verified via `lake exe axioms --root Papers`, all declarations depend only on Lean's foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) plus 2 reusable `PaperLib` megatheorems (`PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.heckenberger_rankThree_isArithmetic_iff` for Heckenberger's rank-3 Table 2 classification, and `PaperLib.NicholsAlgebra.kharchenko_heckenberger_pbw_basis` for the Kharchenko–Heckenberger PBW basis finiteness theorem). Section 2 (`Lemma 2.1`), all rank-2 diagram classifications (`isRankTwoTableA1GDD_iff_isSection2Rank2Seed`, `Proposition 4.1`, `Lemma 4.2`, `Theorem 4.3`), all 26 Appendix vertex-omission theorems, and all source disproofs and non-vacuity witnesses are proved under standard Lean axioms alone.
