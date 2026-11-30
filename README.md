# Monotonizing shifts of optimal hypergeometric acceptance intervals never exceed one point

A proof of the conjecture stated by Jay Bartroff, Gary Lorden and Lijia Wang at the end of
*Optimal and fast confidence intervals for hypergeometric successes*, The American Statistician 77(2) (2023)
151–159, doi:[10.1080/00031305.2022.2128421](https://doi.org/10.1080/00031305.2022.2128421), arXiv:2109.05624.

The confidence intervals, the notion of α max optimal acceptance intervals, the shifting construction
(their Theorem 3.1) and the conjecture are all due to those authors; several steps below (the one-step difference
formula, the exchange lemma, the "one endpoint at a time" lemma) are taken from their appendices. This note only
adds the short argument that settles the question they left open.

Full statement and proof: [`NOTE.md`](NOTE.md).

Zenodo: concept DOI [10.5281/zenodo.24688375](https://doi.org/10.5281/zenodo.24688375) (all versions); v1.0.0 is
[10.5281/zenodo.24688376](https://doi.org/10.5281/zenodo.24688376); v1.1.0 (adds the Lean 4 formalization) is
[10.5281/zenodo.24691218](https://doi.org/10.5281/zenodo.24691218).

## 1. The conjecture

X ~ Hyper(M, n, N) is the number of special items in a simple random sample of n from a population of N items, M of
them special. To build a confidence interval for M, the authors invert acceptance intervals [a_M, b_M] for the
hypotheses H(M) that are *α max optimal*: as short as a level-α acceptance set can be, and of maximal probability
among sets of that size. The endpoints a_M, b_M need not be monotone in M, so their Theorem 3.1 replaces
[a_M, b_M] by the same interval shifted up by ā_M − a_M, where ā_M = max_{M' ≤ M} a_{M'}, or shifted down by
b_M − b̲_M, where b̲_M = min_{M' ≥ M} b_{M'}. The shifted intervals are still level-α and of minimal length, and
their endpoints are nondecreasing.

> "We have observed in the numerical examples included in Section 6, as well as extensive further computations not
> included in this paper, that the needed shifts in Theorem 3.1 seem to never exceed a single point. This is not
> needed in our theory but we close by mentioning it as a tantalizing conjecture."
> (Bartroff, Lorden and Wang 2023, Section 7)

## 2. The result

**Theorem.** Let N ≥ 1, 1 ≤ n ≤ N, α ∈ (0, 1) and 0 ≤ M' < M ≤ N.

- (a) If [a', b'] is a level-α, P_{M'}-maximizing interval for M' and [a, b] is an α max optimal interval for M,
  then a ≥ a' − 1.
- (b) If [a', b'] is an α max optimal interval for M' and [a, b] is a level-α, P_M-maximizing interval for M, then
  b' ≤ b + 1.

**Corollary (the conjecture).** For every α max optimal collection {[a_M, b_M]} over a set of consecutive values
of M, both shifts ā_M − a_M and b_M − b̲_M are 0 or 1. This holds for the authors' Algorithm 1, for any other way
of breaking ties between equally probable points, for every N, n and every α ∈ (0, 1).

The bound is attained: N = 22, n = 4, 0.5352 ≤ α < 0.5407 gives [a_5, b_5] = [1, 1] and [a_6, b_6] = [0, 1].

**Idea of the proof.** If a ≤ a' − 2, then b ≥ b' (the authors' Lemma B.5), so [a', b'] ⊆ [a + 2, b + 1]. Because
[a, b] is probability-maximizing at M, P_M(a + 1) ≥ P_M(b + 1), hence P_M([a + 1, b]) ≥ P_M([a + 2, b + 1]). The same
inequality between point masses holds at every smaller M'' (total positivity), and by the authors' one-step formula
(their eq. (27)) it makes M'' ↦ P_{M''}([a + 2, b + 1]) nondecreasing up to M. So
P_M([a + 1, b]) ≥ P_{M'}([a + 2, b + 1]) ≥ P_{M'}([a', b']) ≥ 1 − α, and [a, b] was not the shortest level-α
interval at M.

## 3. Status of the proof

- The proof in `NOTE.md` is elementary (about one page) and self-contained.
- It was read, in fresh contexts and without our reasoning, by two machine referees (GPT-6.2 Astra and
  Gemini 4 Neon). Both returned CORRECT; their reports and the exact prompt are in `referees/`. Their small wording
  corrections are incorporated.
- The main theorem and corollary are formalized in Lean 4 (sorry-free; standard axioms): Lean v4.36.0 with
  Mathlib, in [`lean/`](lean/). Every ingredient (the hypergeometric probability mass function, total positivity,
  the one-step difference formula, the authors' Lemma B.5, the Key Lemma) is proved there, none is assumed;
  `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (`lean/axioms.txt`). Two machine
  referees checked that the Lean statements say what the note and the paper say (`referees/`). Not formalized: the
  authors' Theorem 3.1 itself, their Algorithm 1, and the N = 22 example. See `NOTE.md`, Section 6, and
  `lean/README.md`.
- **No human referee has read it yet.**

## 4. Computer check (independent of the proof)

All arithmetic is exact (integers; the masses C(M, x)·C(N − M, n − x) share the denominator C(N, n)). Every
α ∈ (0, 1) is covered, because the intervals depend on α only through the position of (1 − α)·C(N, n) among finitely
many partial sums ("cells").

| Program | What it checks | Range | Result |
|---|---|---|---|
| `code/shift_search.c` (C, GMP) | maximum shift over all n, all α; five variants (Algorithm 1 ties on [0, ⌊N/2⌋] and on [0, N]; worst case over all α max optimal collections on both ranges; the two passes of the authors' R function `AO`) | N ≤ 420, all n ≤ N: 88,410 pairs, 651,254,209 cells | maximum shift 1 |
| `code/shift_bruteforce.py` (Python) | the same, from the definition (enumerates all windows) | N ≤ 90 | identical to the C output, line by line |
| `code/key_lemma_check.py` | the Key Lemma and the Theorem, every instance | N ≤ 36 | no failure |
| `code/rcheck.R`, `code/rdiag.py` | the authors' R package hyperMCI 0.1.0 (github.com/bartroff792/hyper, commit 00986b6) against exact arithmetic, N ≤ 60, six values of α | 10,944 tables | all differences are floating-point effects (see below); maximum shift 1 |

Output is in `results/`. To reproduce:

    cc -O2 -o code/shift_search code/shift_search.c -lgmp      # add -I/-L for GMP if needed
    code/shift_search 1 200 1 results/my_search.txt
    python3 code/shift_bruteforce.py 1 60
    python3 code/key_lemma_check.py 1 30

A side observation on the R package (not a criticism of the method): because it sums floating-point probabilities,
its `AMO` table differs from exact Algorithm 1 in 163 entries of the 10,944 tables compared: 127
exact ties that rounding resolves the other way (both answers are α max optimal), and 36 cases where the exact
interval has probability exactly 1 − α (for example N = 5, n = 2, α = 0.1, M = 2: P([0, 1]) = 9/10) and the rounded
sum falls just below it, so one more point is taken.

## 5. Credit and citation

Please cite Bartroff, Lorden and Wang (2023) for the problem and the method, and this note (see `CITATION.cff`) for
the proof. Gary Lorden died in October 2023; this note is offered with respect for his work.

The mathematics, code and text were produced by Claude Code agents (Claude Fable 5.2, Anthropic) directed by the
author, who is responsible for the work.

License: Apache-2.0.
