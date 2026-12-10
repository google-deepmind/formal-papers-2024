# Formalization of `arxiv-2402.10808`: *Most integers are not a sum of two palindromes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of:

> Dmitrii Zakharov, *Most integers are not a sum of two palindromes*, Mathematical Proceedings of
> the Cambridge Philosophical Society (2024), `arXiv:2402.10808`
> (`main.tex`).

## Formalization Notes

Paper: Dmitrii Zakharov, *Most integers are not a sum of two palindromes*, `arXiv:2402.10808`
(`main.tex`).

### Note 1 — Missing Lower-Half Block Separation in Proposition 1 (`prop1`) for $t \in \{1, 2\}$

1. **Exact source location**: `main.tex`, lines 191–209, Proposition 1 (`prop1`).
2. **Mathematical counterexample & root cause**:
   For $g \ge 2$, $n \ge 1$, and $0 \le d < n$, the paper sets $t = \lfloor \frac{n}{3(d+2)} \rfloor$
   and counts the number $S(p, q)$ of block indices $1 \le j \le t$ where the $(d+2)$-digit block
   $[(d+2)j,\; (d+2)j + d + 1]$ of $p \in P_n$ equals $a = g^{d+1} + 1$ and that of $q \in P_{n-d}$
   equals $b = 0$. Proposition 1 asserts without further restriction on $(n, d)$ that
   $$
     \#\left\{(p, q) \in P_n \times P_{n-d}: S(p, q) \le \frac{t}{2 g^{2d+4}}\right\}
     \le \exp\!\left(-\frac{t}{8 g^{2d+4}}\right) |P_n|\, |P_{n-d}|,
   $$
   claiming in the proof (lines 205–208) that for $(p, q)$ drawn uniformly from $P_n \times P_{n-d}$,
   $S(p, q)$ is a sum of $t$ independent $\mathrm{Bernoulli}(g^{-2(d+2)})$ random variables.

   For independence (and for non-overlapping symmetric swaps in lines 211–219), all $t$ blocks
   $[(d+2)j,\; (d+2)j + d + 1]$ ($1 \le j \le t$) must lie strictly inside the independent lower
   half $[1,\; \lfloor \frac{n - d - 1}{2} \rfloor]$ of $P_{n-d}$ (and hence also of $P_n$), which
   requires $2(d+2)(t + 1) \le n - d$. While $n \ge 3(d+2)t$ forces
   $$
     (n - d) - 2(d + 2)(t + 1) \ge (t - 3)d + 2t - 4 \ge 0
   $$
   automatically for every $t \ge 3$ (and $t = 0$ holds trivially since $0 \le \exp(0) = 1$), the
   separation fails for small $n$ when $t \in \{1, 2\}$:
   - Take $g = 2$, $n = 10$, $d = 1$ (so $n - d = 9 \ge 1$ and $t = \lfloor 10 / 9 \rfloor = 1$).
   - The $j = 1$ block covers bit positions $\{3, 4, 5\}$. Every $10$-bit palindrome $p \in P_{2, 10}$
     satisfies $p_i = p_{9 - i}$, so $p_4 = p_5$. However, $a = 2^2 + 1 = 5 = (101)_2$ requires
     $(p_3, p_4, p_5) = (1, 0, 1)$, so $p_4 = 0 \ne 1 = p_5$.
   - Consequently $S(p, q) = 0 \le \frac{1}{128}$ for **all** $(p, q) \in P_{2, 10} \times P_{2, 9}$,
     giving LHS $= |P_{2, 10}|\, |P_{2, 9}| = 16 \cdot 16 = 256$, whereas
     RHS $= \exp(-1/512) \cdot 256 < 256$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2402_10808.zakharovMatchCount_two_ten_one_eq_zero` and
     `Papers.arxiv_2402_10808.prop1_unguarded_counterexample` in
     `Papers/arxiv_2402_10808/DigitSwap.lean`, proving `2 ≤ 2`, `1 < 10`,
     `1 ≤ zakharovBlockCount 10 1`, and the negation of the unguarded Proposition 1 inequality.
4. **Sharp amended theorem & impact on downstream results**:
   - `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le`
     (`Papers/arxiv_2402_10808/DigitSwap.lean`) proves Proposition 1 under the exact lower-half
     block separation hypothesis `2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d`, and
     `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le_of_eq_zero_or_three_le` deduces it
     whenever `zakharovBlockCount n d = 0 ∨ 3 ≤ zakharovBlockCount n d` via
     `Papers.arxiv_2402_10808.two_mul_zakharovBlockCount_add_one_le_sub`.
   - **Zero impact on downstream results**: see Note 2, item 4 below — both
     `Papers.arxiv_2402_10808.card_add_basePalindromesOfLength_le` (`DigitSwap.lean`) and all
     Theorem 1 (`main`) statements in `Papers/arxiv_2402_10808/MainTheorem.lean` hold
     **unconditionally** as stated.

### Note 2 — Missing Lower-Half Block Separation in Subset-Swap $2^{S(p, q)}$ Representation Multiplicity (`main.tex` lines 211–219)

1. **Exact source location**: `main.tex`, lines 211–219
   (*"for any $p=\overline{p_0 p_1 \ldots p_1 p_0} \in P_n$,
   $q = \overline{q_0 q_1 \ldots q_1 q_0} \in P_{n-d}$, the sum $s=p+q$ has at least $2^{S(p,q)}$
   distinct representations $s = p'+q'$ for $(p', q') \in P_n \times P_{n-d}$"*).
2. **Mathematical counterexample & root cause**:
   - Note first why Note 1's parameters $(g, n, d) = (2, 10, 1)$ do **not** refute the
     $2^{S(p, q)}$ multiplicity claim: there $S(p, q) = 0$ for every
     $(p, q) \in P_{2, 10} \times P_{2, 9}$, so $2^{S(p, q)} = 2^0 = 1$ holds trivially via $(p, q)$
     itself.
   - Take instead $(g, n, d, p, q) = (2, 11, 1, 1193, 513)$, where $2 \le 2$, $1 < 11$,
     $n - d = 10$, $t = \lfloor 11 / 9 \rfloor = 1$,
     $1193 = 2^{10} + 2^7 + 2^5 + 2^3 + 1 \in P_{2, 11}$, and $513 = 2^9 + 1 \in P_{2, 10}$.
   - On the $j = 1$ block $[3, 5]$, $p = 1193$ has bit slice $(p_3, p_4, p_5) = (1, 0, 1) = 5 = a$
     and $q = 513$ has bit slice $(q_3, q_4, q_5) = (0, 0, 0) = 0 = b$, so $S(1193, 513) = 1$ and
     the unguarded claim asserts at least $2^{S(1193, 513)} = 2$ representations of
     $1193 + 513 = 1706$ in $P_{2, 11} \times P_{2, 10}$.
   - However, $2(d + 2)(t + 1) = 12 > 10 = n - d$: the $j = 1$ block $[3, 5]$ overlaps its mirror
     $[5, 7]$ at bit $5$ in $P_{2, 11}$ and straddles the reflection midpoint $(4, 5)$ (overlapping
     its mirror $[4, 6]$) in $P_{2, 10}$, so replacing $(a, b)$ and $(r(a), r(b))$ by $(a', b')$
     and $(r(a'), r(b'))$ collides on the shared middle digits and prevents the additive
     telescoping on lines 213 and 216. In fact, $1193 + 513 = 1706$ has **only $1$** representation
     in $P_{2, 11} \times P_{2, 10}$ ($1 < 2^1$).
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_unguarded_counterexample` in
     `Papers/arxiv_2402_10808/DigitSwap.lean`, proving `2 ≤ 2`, `1 < 11`,
     `1193 ∈ basePalindromesOfLength 2 11`, `513 ∈ basePalindromesOfLength 2 10`,
     `zakharovMatchCount 2 11 1 1193 513 = 1`, and the negation of the $2^{S(p, q)}$ multiplicity
     inequality at $(p, q) = (1193, 513)$.
4. **Sharp amended theorem & zero downstream impact**:
   - `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_le_card_representations`
     (`Papers/arxiv_2402_10808/DigitSwap.lean`) proves the $2^{S(p, q)}$ representation
     multiplicity bound under the exact lower-half block separation hypothesis
     `2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d`, and
     `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_le_card_representations_of_eq_zero_or_three_le`
     deduces it whenever `zakharovBlockCount n d = 0 ∨ 3 ≤ zakharovBlockCount n d`.
   - **Downstream results require zero added hypotheses**: In the sumset compression bound
     $$
       |P_n + P_{n-d}| \le 2 \exp\!\left(-\frac{n}{30(d+2) g^{2d+4}}\right) |P_n|\, |P_{n-d}|
     $$
     (`main.tex`, line 225), whenever
     $\alpha = \frac{n}{30(d+2) g^{2d+4}} \le \log 2$ we have $2 \exp(-\alpha) \ge 1$ and the bound
     follows immediately from $|P_n + P_{n-d}| \le |P_n|\, |P_{n-d}|$; whenever $\alpha > \log 2$,
     $g \ge 2$ forces $n > 240(d+2)$, so $t \ge 80 \ge 3$ and both amended Proposition 1 and the
     repaired $2^{S(p, q)}$ multiplicity bound apply automatically via
     `Papers.arxiv_2402_10808.two_mul_zakharovBlockCount_add_one_le_sub`. Thus
     `Papers.arxiv_2402_10808.card_add_basePalindromesOfLength_le` (`DigitSwap.lean`) and all
     Theorem 1 (`main`) statements in `Papers/arxiv_2402_10808/MainTheorem.lean` hold
     **unconditionally** with zero added hypotheses.

### Minor Proof-Display Typo Noted (No Statement Change Needed)

- **Location**: `main.tex`, lines 213 and 216 (proof prose for the
  $2^{S(p, q)}$ representation lower bound).
- **Detail**: In an $n$-digit palindrome indexed $0, \dots, n - 1$, the mirror of the $(d+2)$-digit
  interval $[(d+2) j_i,\; (d+2) j_i + d + 1]$ begins at $(n - 1) - ((d+2) j_i + d + 1) =
  n - (d+2) j_i - d - 2$ (and $(n - d) - (d+2) j_i - d - 2$ in $P_{n-d}$), rather than
  $n - (d+2) j_i - d - 1$. Using the exact mirror exponent $n - (d+2) j_i - d - 2$
  (`Nat.natCast_setSymmetricSlice` in `PaperLib/Data/Nat/Palindrome.lean`), the mirror difference
  in $(p' - p) + (q' - q)$ factors as
  $g^{(n - d) - (d+2) j_i - d - 2}\bigl(g^d(r(a') - r(a)) + (r(b') - r(b))\bigr) = 0$ by
  `eq2`, establishing $p' + q' = p + q$ (`Papers.arxiv_2402_10808.zakharovSwapPair_add_eq` in
  `DigitSwap.lean`).

## Source & Attribution

- **Title**: *Most integers are not a sum of two palindromes*
- **Author(s)**: Dmitrii Zakharov
- **Copyright**: Copyright © 2024 Dmitrii Zakharov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10808 (`arXiv:2402.10808v1`); DOI: https://doi.org/10.1017/S0305004124000276; Math. Proc. Camb. Phil. Soc. 177 (2024) 363-366
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Reusable Infrastructure (`PaperLib`)

- `PaperLib/Data/Nat/Palindrome.lean` (re-exported by `PaperLib/Data/Nat.lean`; informal
  Stacks-style outline in `PaperLib/Data/Nat`, `sec:nat-base-palindromes`):
  - `2 ≤ b`-guarded positive base-`b` palindromes (`Nat.IsBasePalindrome`,
    `Nat.not_isBasePalindrome_of_lt_two`), positional digit-symmetry characterization, fixed-length
    and bounded palindrome finsets (`Nat.basePalindromesOfLength`,
    `Nat.basePalindromesOfLength_of_lt_two`, `Nat.basePalindromesOfLength_one`,
    `Nat.basePalindromesBelow`, `Nat.basePalindromesBelow_of_lt_two`), and reflected half-word
    digit reconstruction (`Nat.halfWordDigit`) powering the explicit half-word bijection
    `Nat.basePalindromeHalfWordEquiv` (`Nat.div_pow_mod_basePalindromeHalfWordEquiv_symm_val`,
    `Nat.val_basePalindromeHalfWordEquiv_symm`) and exact general, even, and odd cardinality
    formulas.
  - Arbitrary-offset radix slices (`Nat.digitSlice`), fixed-width digit reversal (`Nat.digitRev`),
    mirror-slice duality (`Nat.digitSlice_mirror_eq_digitRev`), and symmetric lower/upper block
    updates (`Nat.setDigitSlice`, `Nat.setSymmetricSlice`) with palindrome preservation, forward and
    mirrored slice readback (`Nat.digitSlice_setSymmetricSlice_self`,
    `Nat.digitSlice_setSymmetricSlice_mirror`), interval-disjoint frame invariance
    (`Nat.digitSlice_setSymmetricSlice_of_disjoint_Ico`), disjoint commutativity, and exact signed
    difference identity in `ℤ`.

### Paper Formalization (`Papers/arxiv_2402_10808`)

- `Papers/arxiv_2402_10808/PrefixDecomposition.lean`:
  - Sums of two positive base-`g` palindromes (`Papers.arxiv_2402_10808.IsSumOfTwoBasePalindromes`,
    `Papers.arxiv_2402_10808.not_isSumOfTwoBasePalindromes_of_lt_two`,
    `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow`,
    `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow_of_lt_two`) and the `2 ≤ g`-guarded
    `0`-inclusive `Nat.digits`-palindrome comparison
    (`Papers.arxiv_2402_10808.IsSumOfTwoPalindromeDigits`,
    `Papers.arxiv_2402_10808.not_isSumOfTwoPalindromeDigits_of_lt_two`,
    `Papers.arxiv_2402_10808.card_filter_isSumOfTwoPalindromeDigits_le`).
  - Exact radix-power union decomposition
    (`Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow_pow_eq_biUnion`), sumset union bound
    (`eqsum`: `Papers.arxiv_2402_10808.card_sumsOfTwoBasePalindromesBelow_pow_le_sum`), and
    small-length double-sum tail estimate (`eqcrap`:
    `Papers.arxiv_2402_10808.sum_small_length_card_add_basePalindromesOfLength_le`,
    `Papers.arxiv_2402_10808.sum_small_length_card_add_basePalindromesOfLength_le_sixteen`,
    `Papers.arxiv_2402_10808.sum_small_length_le_div_rpow_log`).
- `Papers/arxiv_2402_10808/DigitSwap.lean`:
  - `(d + 2)`-digit swap gadgets `(a, b)` and `(a', b')` satisfying `eq2`
    (`Papers.arxiv_2402_10808.zakharovBlock_add_eq`,
    `Papers.arxiv_2402_10808.zakharovBlock_digitRev_add_eq`).
  - Aligned block count `t = n / (3 * (d + 2))` and match statistic `S(p, q)` (`eqp`, `eqq`,
    `Papers.arxiv_2402_10808.zakharovMatchCount`,
    `Papers.arxiv_2402_10808.mem_zakharovMatchedIndices_iff_ofDigits`).
  - Compiling counterexample to unguarded Proposition 1 at `(g, n, d) = (2, 10, 1)`
    (`Papers.arxiv_2402_10808.zakharovMatchCount_two_ten_one_eq_zero`,
    `Papers.arxiv_2402_10808.prop1_unguarded_counterexample`) and sharp repaired lower-tail bound
    (`prop1`: `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le`,
    `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le_of_eq_zero_or_three_le`; see
    `## Formalization Notes`).
  - Subset-indexed symmetric swaps (`Papers.arxiv_2402_10808.zakharovSwapPair`), compiling
    counterexample to the unguarded `2 ^ S(p, q)` representation-multiplicity claim at
    `(g, n, d, p, q) = (2, 11, 1, 1193, 513)`
    (`Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_unguarded_counterexample`) alongside its
    sharp amended bounds (`Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_le_card_representations`,
    `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_le_card_representations_of_eq_zero_or_three_le`;
    see `## Formalization Notes`), and the **unconditional** sumset compression bound
    (`Papers.arxiv_2402_10808.card_add_basePalindromesOfLength_le`, line 225).
- `Papers/arxiv_2402_10808/MainTheorem.lean`:
  - Large-length double-sum estimate `< g ^ k / k`
    (`Papers.arxiv_2402_10808.sum_large_length_eventually_lt_of_lt_half`,
    `Papers.arxiv_2402_10808.sum_large_length_card_add_basePalindromesOfLength_eventually_lt`).
  - Sharp exponent `< 1 / 4` bound
    (`Papers.arxiv_2402_10808.eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter`),
    explicit `c = 1 / 10` bound
    (`Papers.arxiv_2402_10808.eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth`), all
    formulations of Theorem 1 (`main`:
    `Papers.arxiv_2402_10808.exists_pos_eventually_card_sumsOfTwoBasePalindromes_lt_le`,
    `Papers.arxiv_2402_10808.exists_pos_forall_ge_card_sumsOfTwoBasePalindromes_lt_le`,
    `Papers.arxiv_2402_10808.exists_pos_eventually_real_card_sumsOfTwoBasePalindromes_lt_le`,
    `Papers.arxiv_2402_10808.exists_pos_eventually_card_sumsOfTwoBasePalindromes_le_le`,
    `Papers.arxiv_2402_10808.exists_pos_eventually_card_sumsOfTwoPalindromeDigits_lt_le`), natural
    density zero (`Papers.arxiv_2402_10808.tendsto_density_sumsOfTwoBasePalindromes_zero`), and
    decimal (`g = 10`) / binary (`g = 2`) concrete radix witnesses.
- `Papers/arxiv_2402_10808.lean`: umbrella module re-exporting all three paper modules.

## Source-to-Lean Correspondence Summary

| Source Item (`main.tex`) | Primary Lean Declarations |
|:--- |:--- |
| Eq. (`eq1`), lines 129–133 | `Nat.IsBasePalindrome`, `Nat.not_isBasePalindrome_of_lt_two`, `Nat.length_digits_eq_iff`, `Nat.palindrome_digits_iff_forall_div_pow_mod_eq` |
| Theorem 1 (`main`), lines 135–141 | `Papers.arxiv_2402_10808.exists_pos_eventually_card_sumsOfTwoBasePalindromes_lt_le`, `Papers.arxiv_2402_10808.exists_pos_forall_ge_card_sumsOfTwoBasePalindromes_lt_le`, `Papers.arxiv_2402_10808.exists_pos_eventually_real_card_sumsOfTwoBasePalindromes_lt_le`, `Papers.arxiv_2402_10808.not_isSumOfTwoBasePalindromes_of_lt_two`, `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow_of_lt_two` |
| Half-word enumeration & exact `\|P_n\|`, lines 145–150, 162 | `Nat.basePalindromesOfLength_one`, `Nat.halfWordDigit`, `Nat.basePalindromeHalfWordEquiv`, `Nat.div_pow_mod_basePalindromeHalfWordEquiv_symm_val`, `Nat.val_basePalindromeHalfWordEquiv_symm`, `Nat.card_basePalindromesOfLength`, `Nat.card_basePalindromesOfLength_of_even`, `Nat.card_basePalindromesOfLength_of_odd`, `Nat.card_basePalindromesOfLength_le` |
| Power-of-`g` decomposition & Eq. (`eqsum`), lines 155–161 | `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow_pow_eq_biUnion`, `Papers.arxiv_2402_10808.card_sumsOfTwoBasePalindromesBelow_pow_le_sum` |
| Small-`m` bound (`eqcrap`), lines 162–169 | `Papers.arxiv_2402_10808.sum_small_length_card_add_basePalindromesOfLength_le`, `Papers.arxiv_2402_10808.sum_small_length_card_add_basePalindromesOfLength_le_sixteen`, `Papers.arxiv_2402_10808.sum_small_length_le_div_rpow_log` |
| Swap gadgets & Eq. (`eq2`), lines 172–188 | `Papers.arxiv_2402_10808.zakharovBlockA`, `Papers.arxiv_2402_10808.zakharovBlockB`, `Papers.arxiv_2402_10808.zakharovBlockA'`, `Papers.arxiv_2402_10808.zakharovBlockB'`, `Papers.arxiv_2402_10808.zakharovBlock_add_eq`, `Papers.arxiv_2402_10808.zakharovBlock_digitRev_add_eq` |
| Matched blocks (`eqp`, `eqq`), lines 191–198 | `Papers.arxiv_2402_10808.zakharovBlockCount`, `Papers.arxiv_2402_10808.zakharovMatchedIndices`, `Papers.arxiv_2402_10808.zakharovMatchCount`, `Papers.arxiv_2402_10808.mem_zakharovMatchedIndices_iff_ofDigits` |
| Proposition 1 (`prop1`), lines 200–209 | `Papers.arxiv_2402_10808.zakharovMatchCount_two_ten_one_eq_zero`, `Papers.arxiv_2402_10808.prop1_unguarded_counterexample` (formalization note), `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le`, `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le_of_eq_zero_or_three_le` |
| Subset swaps & `2 ^ S(p, q)` multiplicity, lines 211–219 | `Nat.setSymmetricSlice`, `Nat.digitSlice_setSymmetricSlice_mirror`, `Nat.digitSlice_setSymmetricSlice_of_disjoint_Ico`, `Papers.arxiv_2402_10808.zakharovSwapPair`, `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_unguarded_counterexample` (formalization note), `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_le_card_representations`, `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_le_card_representations_of_eq_zero_or_three_le` |
| Unconditional sumset bound, lines 220–226 | `Papers.arxiv_2402_10808.card_add_basePalindromesOfLength_le` |
| Large-`m` sum & `c < 1 / 4` (`c = 0.1`), lines 227–234 | `Papers.arxiv_2402_10808.sum_large_length_card_add_basePalindromesOfLength_eventually_lt`, `Papers.arxiv_2402_10808.eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter`, `Papers.arxiv_2402_10808.eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth` |

## Related formalizations

- [https://github.com/ronak14p/green95-lean](https://github.com/ronak14p/green95-lean) — Independent Lean 4 formalization referencing arXiv:2402.10808.
