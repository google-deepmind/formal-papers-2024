# Single-Set Cubical Categories (`arXiv:2401.10553v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Philippe Malbos, Tanguy Massacrier, and Georg Struth**, *"Single-set
cubical categories and their formalisation with a proof assistant (extended version)"*,
`arXiv:2401.10553v3` (`cs.LO`, `math.CT`, submitted 2024-01-19).

## Formalization Notes

All entries below refer to the compiled LaTeX source
`formal_arXiv_ExtendedVersion_V1.tex` (`arXiv:2401.10553v3`).
Each counterexample is formalized on non-degenerate cubical categories in
[ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean).

### 1. Missing 3-connection associativity axiom in single-set cubical $\omega$-categories with connections

- **Source location (`arXiv:2401.10553v3`)**:
  - Section 2.3, Definition 2.3.1 (lines 1113–1134)
  - Section 4.4, Isabelle listing `cubical_omega_category_connections` (lines 2872–2895)
  - Section 3.3, Lemma 3.3.3 (line 2280) and Theorem 3.3.1 (line 2253)
  - Section 3.4, Theorem 3.4.1 (line 2505)
  - Appendix A.3 (Proof of Lemma 3.3.3, lines 3804–3810)
- **Note**: Definition 2.3.1 lists axioms (i)–(vi) (and the Isabelle class `cubical_omega_category_connections` lists the corresponding 11 equations), without including the 3-connection associativity identity $\gamma_i^\alpha \gamma_{i+1}^\alpha x = \gamma_{i+1}^\alpha s_i \gamma_{i+1}^\alpha x$ for $x \in \mathcal{S}^{i,i+1}$. On the classical side, Section 3.1 (definition of classical cubical $\omega$-categories with connections, item (v), lines 1759–1764) requires $\Gamma_{n+1,i}^\alpha \Gamma_{n,i}^\alpha = \Gamma_{n+1,i+1}^\alpha \Gamma_{n,i}^\alpha$. In Appendix A.3 (lines 3804–3810), the verification that $F_{\mathrm{C}}^\Gamma(\mathcal{S})$ satisfies that classical law writes
  $$\Gamma_{k+1,i}^\alpha \Gamma_{k,i}^\alpha = \tilde{s}_i \tilde{s}_{i+1} \gamma_i^\alpha \tilde{s}_{i+2} \dots \tilde{s}_k \gamma_i^\alpha \tilde{s}_i \dots \tilde{s}_{k-1} = \gamma_{i+1}^\alpha \tilde{s}_{i+1} \dots \tilde{s}_k \gamma_i^\alpha \tilde{s}_i \dots \tilde{s}_{k-1},$$
  which does not follow from axioms (i)–(vi) alone.
- **Lean counterexample**:
  - In [QuadCubeConnBase.lean](Papers/arxiv_2401_10553/QuadCubeConnBase.lean), `quadCubeConnBase` satisfies all 31 axioms of `ClassCubOmegaConnCatBase` and the $(\omega, 0)$-groupoid axiom `quadCubeConnBase_isOmegaZero`, while violating `conn_conn_eq'` (`quadCubeConnBase_not_conn_assoc`).
  - In [ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean), `erratum1_singleSet_conn_assoc_independent` shows that `fsgBaseObj quadCubeConnBase` satisfies every axiom of `SingleSetCubOmegaConnCatBase` (i.e. all axioms in Definition 2.3.1 and the Isabelle class `cubical_omega_category_connections` in Section 4.4) as well as `IsOmegaPCat 0` (`fsgBaseObj_quadCubeConnBase_isOmegaZero`), yet fails $\gamma_1^+ \gamma_2^+ x = \gamma_2^+ s_1 \gamma_2^+ x$ on a cell $x \in \mathcal{S}^{1,2}$.
  - `erratum1_fcgBaseObj_not_conn_conn_eq` shows that `fcgBaseObj (fsgBaseObj quadCubeConnBase)` violates `ClassCubOmegaConnCat.conn_conn_eq'`, so $F_{\mathrm{C}}^\Gamma$ is not well-defined into $\mathsf{Cub}_\omega^\Gamma$ (nor $\mathsf{Cub}_{(\omega,p)}^\Gamma$) without this axiom.
- **Amended formalization**: `SingleSetCubOmegaConnCat.conn_assoc'` in [Connections.lean](Papers/arxiv_2401_10553/Connections.lean), enabling `fcgObj` and `fsgObj` in [EquivalenceConnFunctors.lean](Papers/arxiv_2401_10553/EquivalenceConnFunctors.lean) and the equivalences `equivSinSetClassConn` and `equivSinSetClassConnInv` in [EquivalenceConnInv.lean](Papers/arxiv_2401_10553/EquivalenceConnInv.lean).

### 2. Subscript typo in Lemma 2.3.4(i)

- **Source location (`arXiv:2401.10553v3`)**: Section 2.3, Lemma 2.3.4, item (i) (line 1412).
- **Note**: Item (i) states "$\delta_j^\alpha \gamma_j^{-\alpha} x = \delta_{j+1}^\alpha x$ and $\delta_{j+1}^\alpha \gamma_j^{-\alpha} x = \delta_{j+1}^\alpha x$ if $x \in \mathcal{S}^i$" rather than "if $x \in \mathcal{S}^j$".
- **Lean counterexample**: `erratum2_lemmaInvConnProp0_wrong_index` in [ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean) exhibits $x \in \mathcal{S}^1$ ($i = 1, j = 2, \alpha = +$) in `FSG.obj (abelianCubicalNerve ℤ).toClassCubOmegaConnCat` where both $\delta_2^+ \gamma_2^- x = \delta_3^+ x$ and $\delta_3^+ \gamma_2^- x = \delta_3^+ x$ fail.
- **Amended formalization**: `SingleSetCubOmegaConnCatBase.face_conn_opp_self` and `SingleSetCubOmegaConnCatBase.face_conn_opp_succ` in [Connections.lean](Papers/arxiv_2401_10553/Connections.lean) assume `C.IsFixed j hj x` ($x \in \mathcal{S}^j$).

### 3. Missing non-equality conditions for $r_i$-inverses and symmetries

- **Source location (`arXiv:2401.10553v3`)**: Section 2.4, Lemma 2.4.6, items (iii) and (iv) (lines 1545–1546).
- **Note**:
  - Item (iii) prints "$r_i s_{i-1} x = s_{i-1} x$ and $r_i s_j y = s_j r_i y$ if $j \neq i-1$, $x \in \mathcal{S}^{i-1}$ and $y \in \mathcal{S}^j$", omitting the hypothesis $j \neq i$.
  - Item (iv) prints "$r_i \tilde{s}_i x = \tilde{s}_i x$ and $r_i \tilde{s}_j y = \tilde{s}_j r_i y$ if $j \neq i$, $x \in \mathcal{S}^{i+1}$ and $y \in \mathcal{S}^{j+1}$", omitting the hypothesis $j + 1 \neq i$ (equivalently $j \neq i - 1$).
- **Lean counterexamples**: On `(FSGInv 0).obj (abelianCubicalNerve ℤ)` in [ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean):
  - `erratum3_rInv_sym_requires_ne` exhibits an $r_2$-invertible cell $y \in \mathcal{S}^2$ ($i = j = 2$) where $r_2 (s_2 y) \neq s_2 (r_2 y)$.
  - `erratum3_rInv_invSym_requires_succ_ne` exhibits an $r_2$-invertible cell $y \in \mathcal{S}^2$ ($i = 2, j = 1$) where $r_2 (\tilde{s}_1 y) \neq \tilde{s}_1 (r_2 y)$.
- **Amended formalization**: `SingleSetCubOmegaConnCatBase.rInv_sym_ne` and `SingleSetCubOmegaConnCatBase.rInv_invSym_ne` (and their `SingleSetCubOmegaInvCat` counterparts in [Inverses.lean](Papers/arxiv_2401_10553/Inverses.lean)) require both `j ≠ i` and `j + 1 ≠ i`.

### 4. Missing $i \neq j$ guard in the classical interchange law

- **Source location (`arXiv:2401.10553v3`)**: Section 3.1, Definition 3.1.1, item (v) (lines 1672 and 1688).
- **Note**: The axiom list is quantified over "all $1 \le i, j \le n$", and item (v) states $(a \star_{n,i} b) \star_{n,j} (c \star_{n,i} d) = (a \star_{n,j} c) \star_{n,i} (b \star_{n,j} d)$ without the condition $i \neq j$ (which for $i = j$ would force every $\star_{n,i}$ to be commutative via Eckmann–Hilton).
- **Lean counterexample**: `groupCubicalNerve (Equiv.Perm (Fin 3))` ([GroupCubicalNerve.lean](Papers/arxiv_2401_10553/GroupCubicalNerve.lean)) satisfies all axioms of `ClassCubOmegaCat` (and `ClassCubOmegaConnCat`), while `erratum4_classCubOmegaCat_not_interchange_self` ([ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean)) exhibits $1$-cells failing the $i = j = 1$ interchange equation.
- **Amended formalization**: `ClassCubOmegaCat.interchange'` and `ClassCubNCat.interchange'` in [ClassicalCubical.lean](Papers/arxiv_2401_10553/ClassicalCubical.lean) include `i ≠ j`.

### 5. Composability index in Lemma 2.2.10(ii)

- **Source location (`arXiv:2401.10553v3`)**: Section 2.2, Lemma 2.2.10, item (ii) (line 1029).
- **Note**: The statement prints "$s_i (x \circ_i y) = s_i x \circ_{i+1} s_i y$ if $x, y \in \mathcal{S}^i$ and $\Delta_j(x, y)$", with $\Delta_j(x, y)$ instead of $\Delta_i(x, y)$ (the authors' Isabelle listing `sym_func1` at lines 2904–2908 uses `DD i x y`).
- **Lean counterexample**: `erratum5_lemmaInvSymProp0_wrong_composable_index` in [ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean) exhibits $x, y \in \mathcal{S}^2$ ($i = 2, j = 1$) in `FSG.obj (abelianCubicalNerve ℤ).toClassCubOmegaConnCat` satisfying $\Delta_1(x, y)$ for which $\Delta_2(x, y)$ fails.
- **Amended formalization**: `SingleSetCubOmegaCat.sym_comp_self` in [SingleSetCubicalProps.lean](Papers/arxiv_2401_10553/SingleSetCubicalProps.lean) assumes `C.Composable i hi x y` ($\Delta_i(x, y)$).

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg Struth,
"Single-set cubical categories and their formalisation with a proof assistant (extended version)",
`arXiv:2401.10553 (v3)`, <https://arxiv.org/abs/2401.10553>. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>), provided
without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied.

## Scope

- **Mathematical scope**: Every definition, lemma, proposition, and theorem in Sections 2 and 3
  (together with Appendices A.1–A.4) is formalized in Lean 4 inside `namespace Papers.arxiv_2401_10553`,
  including the three categorical equivalences:
  - `equivSinSetClass : SingleSetCubOmegaCat.Obj.{u} ≌ ClassCubOmegaCat.{u}`
    (Theorem 3.2.1)
  - `equivSinSetClassConn : SingleSetCubOmegaConnCat.Obj.{u} ≌ ClassCubOmegaConnCat.{u}`
    (Theorem 3.3.1)
  - `equivSinSetClassConnInv (p : ℕ) : SingleSetCubOmegaInvCat.Obj.{u} p ≌ ClassCubOmegaInvCat.{u} p`
    (Theorem 3.4.1)
  Section 4 (`Formalisation with Isabelle/HOL`) describes Isabelle/HOL encodings rather than new
  theorems; its algebraic hierarchy (`multimagma`, `multisemigroup`, `st_op`, `st_multimagma`,
  `catoid`, `single_set_category`, `symcomp`, `inv_symcomp`) and worked proofs (`sym_func1`,
  `inv_sym_face`, Proposition 2.4.8) are realized natively in Lean 4 across the corresponding
  modules. Finite-$n$ truncations and truncation functors (`U^n_m`, `U_m`) are formalized for all
  variants; as noted in the paper (Section 3 intro), the finite-$n$ categorical equivalences are
  omitted as routine analogues of the $\omega$-dimensional theorems.
- **Repaired source statements**: Five statements in `arXiv:2401.10553v3` require missing side
  conditions, index corrections, or the 3-connection associativity axiom `conn_assoc'`. Each is
  repaired in the main formalization and refuted in its stated form by compiling countermodels on
  non-degenerate cubical categories in [ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean) and
  `## Formalization Notes`.
- **Non-vacuity**: Concrete non-degenerate cubical structures are instantiated in
  `SingleSetCat.exists_nontrivial_singleSetCat`,
  `SingleSetCubOmegaCat.exists_nontrivial_singleSetCubOmegaCat`,
  `abelianCubicalNerve`, `abelianCubicalNerve_isOmegaZero`,
  `exists_nontrivial_classCubOmegaInvCat`, `exists_nontrivial_singleSetCubOmegaConnCat`,
  `exists_nontrivial_singleSetCubOmegaInvCat`, `groupCubicalNerve`, and `quadCubeConnBase`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2401.10553v3`) | Key Results / Topics | Lean Module(s) |
| --- | --- | --- |
| Root export | Umbrella import of all 18 modules | [`Papers/arxiv_2401_10553.lean`](Papers/arxiv_2401_10553/) |
| Sec. 2.1, Sec. 4.2 | Single-set 1-categories (Sec. 2.1.1), Remark 2.1.2 (catoids), Lemma 2.1.7, `StreetOneCat` bridge | [SingleSetCat.lean](Papers/arxiv_2401_10553/SingleSetCat.lean) |
| Sec. 2.2, Sec. 4.3 | Single-set cubical categories (Sec. 2.2.1), fixed-point lattice (Sec. 2.2.3), Lemma 2.2.7, `symcomp`/`invSymcomp` | [SingleSetCubical.lean](Papers/arxiv_2401_10553/SingleSetCubical.lean) |
| Sec. 2.2, Sec. 4.4 | Lemma 2.2.10, Lemma 2.2.11, fixed-point lattice, `sym_func1` | [SingleSetCubicalProps.lean](Papers/arxiv_2401_10553/SingleSetCubicalProps.lean) |
| Sec. 2.2, Sec. 4.3 | Iterated symmetry braiding and `invSymcomp`/`symcomp` commutation laws | [SingleSetIteratedSym.lean](Papers/arxiv_2401_10553/SingleSetIteratedSym.lean) |
| Sec. 2.2 | Truncations $U^n_m$, $U_m$ on `SingleSetCubNCat` and `SingleSetCubOmegaCat` | [SingleSetTruncations.lean](Papers/arxiv_2401_10553/SingleSetTruncations.lean) |
| Sec. 2.3, Sec. 4.4 | Connections (Def. 2.3.1), `conn_assoc'`, Lemma 2.3.4, connection truncations | [Connections.lean](Papers/arxiv_2401_10553/Connections.lean) |
| Sec. 2.4, Sec. 4.5 | Inverses (Sec. 2.4), Lemma 2.4.6, Lemma 2.4.7, Proposition 2.4.8, $(n,p)$ truncations | [Inverses.lean](Papers/arxiv_2401_10553/Inverses.lean) |
| Sec. 3.1 | Classical cubical categories (Def. 3.1.1), `ClassCubOmegaCat`, `ClassCubNCat`, truncations, `degenLastDiagram` | [ClassicalCubical.lean](Papers/arxiv_2401_10553/ClassicalCubical.lean) |
| Sec. 3.1 | Classical connections and inverses, `ClassCubOmegaConnCat`, `ClassCubOmegaInvCat` | [ClassicalCubicalConn.lean](Papers/arxiv_2401_10553/ClassicalCubicalConn.lean) |
| Non-vacuity & formalization notes base | Normalized cubical nerve `abelianCubicalNerve A` ($(\omega, 0)$-groupoid for abelian groups) | [AbelianCubicalNerve.lean](Papers/arxiv_2401_10553/AbelianCubicalNerve.lean) |
| Note 4 model | Cubical nerve `groupCubicalNerve G` for possibly non-abelian groups | [GroupCubicalNerve.lean](Papers/arxiv_2401_10553/GroupCubicalNerve.lean) |
| Note 1 model | Four-vertex cubical $(\omega, 0)$-base `quadCubeConnBase` failing `conn_conn_eq'` | [QuadCubeConnBase.lean](Papers/arxiv_2401_10553/QuadCubeConnBase.lean) |
| Sec. 3.2.1, App. A.1 | Functor `FC` (Sec. 3.2.2, Lemma 3.2.3, App. A.1) | [EquivalenceFC.lean](Papers/arxiv_2401_10553/EquivalenceFC.lean) |
| Sec. 3.2.2, App. A.2 | Functor `FS` (Sec. 3.2.4, Lemma 3.2.5, App. A.2) | [EquivalenceFS.lean](Papers/arxiv_2401_10553/EquivalenceFS.lean) |
| Sec. 3.2.3–3.2.4 | Lemma 3.2.7, Lemma 3.2.9, Theorem 3.2.1 (`equivSinSetClass`) | [EquivalenceBasic.lean](Papers/arxiv_2401_10553/EquivalenceBasic.lean) |
| Sec. 3.3, App. A.3–A.4 | Functors `FCG`, `FSG` (Lemma 3.3.3, Lemma 3.3.5, App. A.3–A.4) | [EquivalenceConnFunctors.lean](Papers/arxiv_2401_10553/EquivalenceConnFunctors.lean) |
| Sec. 3.3–3.4 | Lemma 3.3.7, Lemma 3.3.9, Theorem 3.3.1, Theorem 3.4.1 | [EquivalenceConnInv.lean](Papers/arxiv_2401_10553/EquivalenceConnInv.lean) |
| Formalization notes | Compiling countermodels for Formalization notes 1–5 | [ErrataWitnesses.lean](Papers/arxiv_2401_10553/ErrataWitnesses.lean) |

## Related formalizations

- **AFP CubicalCategories (Isabelle/HOL formalization by Georg Struth and Tanguy Massacrier)** ([https://www.isa-afp.org/entries/CubicalCategories.html](https://www.isa-afp.org/entries/CubicalCategories.html)) — Authors' original Isabelle/HOL formalization in the Archive of Formal Proofs (January 2024) accompanying arXiv:2401.10553; this Lean 4 package is an independent AI-generated formalization from the paper.
