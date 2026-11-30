# Monotonizing shifts of optimal hypergeometric acceptance intervals never exceed one point

A proof of the conjecture of Bartroff, Lorden and Wang (The American Statistician 77 (2023) 151–159, Section 7).

## 1. Setting

Fix integers N ≥ 1 and 1 ≤ n ≤ N. For M ∈ [N] := {0, 1, …, N} and every integer x put

    w_M(x) = C(M, x) · C(N − M, n − x),        P_M(x) = w_M(x) / C(N, n),

with the convention C(m, j) = 0 unless 0 ≤ j ≤ m. So P_M is the probability mass function of X ~ Hyper(M, n, N):
the number of special items in a simple random sample of size n from a population of N items of which M are special.
P_M(x) > 0 exactly when max(0, M + n − N) ≤ x ≤ min(n, M). For a set S of integers, P_M(S) = Σ_{x ∈ S} P_M(x).
Intervals [c, d] are sets of consecutive integers {c, …, d}.

Definitions (Bartroff–Lorden–Wang, Definition 3.1). Fix α ∈ (0, 1) and M ∈ [N]. A set S ⊆ [n] is

- **level-α** for M if P_M(S) ≥ 1 − α;
- **α optimal** for M if P_M(S) ≥ 1 − α and P_M(S*) < 1 − α for every S* ⊆ [n] with |S*| < |S|;
- **P_M-maximizing** if every element of S has positive P_M-probability and P_M(S) ≥ P_M(S*) for every S* ⊆ [n]
  with |S*| = |S|;
- **α max optimal** for M if it is α optimal for M and P_M-maximizing.

A collection {[a_M, b_M] : M ∈ 𝓜}, with 𝓜 ⊆ [N] a set of consecutive integers, is α max optimal if each
[a_M, b_M] is an α max optimal interval for M. Theorem 3.1 of Bartroff–Lorden–Wang makes the endpoints of such a
collection nondecreasing in M by setting

    ā_M = max_{M' ∈ 𝓜, M' ≤ M} a_{M'},        b̲_M = min_{M' ∈ 𝓜, M' ≥ M} b_{M'},

and shifting [a_M, b_M] up by ā_M − a_M when this is positive, or down by b_M − b̲_M when this is positive (they
prove that the two cannot both be positive). These two numbers are **the shifts**. The conjecture is that the shifts
never exceed one.

## 2. Result

**Theorem 1.** Let N ≥ 1, 1 ≤ n ≤ N, α ∈ (0, 1) and 0 ≤ M' < M ≤ N.

(a) If [a', b'] is a level-α, P_{M'}-maximizing interval for M', and [a, b] is an α max optimal interval for M, then
    a ≥ a' − 1.

(b) If [a', b'] is an α max optimal interval for M', and [a, b] is a level-α, P_M-maximizing interval for M, then
    b' ≤ b + 1.

**Corollary 2 (the conjecture).** For all integers N ≥ 1 and 1 ≤ n ≤ N, every α ∈ (0, 1), every set 𝓜 ⊆ [N] of
consecutive integers and every α max optimal collection {[a_M, b_M] : M ∈ 𝓜},

    0 ≤ ā_M − a_M ≤ 1    and    0 ≤ b_M − b̲_M ≤ 1    for all M ∈ 𝓜.

In particular this holds for the intervals produced by Algorithm 1 of Bartroff–Lorden–Wang on 𝓜 = [⌊N/2⌋] (their
use of Theorem 3.1; these are α max optimal by their Lemma 4.1), for the reflected collection on [N] (α max optimal
by their Lemma B.3), and for any other rule for breaking ties between equally probable points.

*Proof of Corollary 2 from Theorem 1.* Both shifts are ≥ 0 because M itself is among the indices over which the
maximum and the minimum are taken. An α max optimal interval is level-α and maximizing. If ā_M = a_{M'} with
M' ≤ M, then either M' = M and the shift is 0, or M' < M and part (a) gives a_M ≥ a_{M'} − 1. If b̲_M = b_{M''}
with M'' ≥ M, then either M'' = M and the shift is 0, or M'' > M and part (b) applied to the pair M < M'' gives
b_M ≤ b_{M''} + 1. ∎

The bound is attained: for N = 22, n = 4 and any α with 783/1463 ≤ α < 113/209 (about 0.535 to 0.541),
w_5 = (2380, 3400, 1360, 170, 5) and w_6 = (1820, 3360, 1800, 320, 15) out of C(22, 4) = 7315, so that the unique
α max optimal intervals are [1, 1] for M = 5 (3400/7315 ≥ 1 − α) and [0, 1] for M = 6 (3360/7315 < 1 − α, and
1820 > 1800), a shift of exactly one.

## 3. Proof of Theorem 1

**Fact 1 (total positivity).** For M₁ < M₂ in [N] and integers x₁ < x₂,

    P_{M₁}(x₂) · P_{M₂}(x₁) ≤ P_{M₁}(x₁) · P_{M₂}(x₂),

and the inequality is strict when all four probabilities are positive.

*Proof.* First, for integers 0 ≤ A₁ < A₂ and y₁ < y₂: C(A₁, y₂) C(A₂, y₁) ≤ C(A₁, y₁) C(A₂, y₂), strictly if all
four are positive. Indeed, if the left side is not 0 then 0 ≤ y₁ < y₂ ≤ A₁ < A₂, all four coefficients are positive,
and C(A₂, y)/C(A₁, y) = ∏_{j = A₁+1}^{A₂} j/(j − y) is strictly increasing in y on 0 ≤ y ≤ A₁.
Apply this with (A₁, A₂, y₁, y₂) = (M₁, M₂, x₁, x₂), and with (A₁, A₂, y₁, y₂) = (N − M₂, N − M₁, n − x₂, n − x₁),
which reads C(N − M₂, n − x₁) C(N − M₁, n − x₂) ≤ C(N − M₂, n − x₂) C(N − M₁, n − x₁). Multiplying the two
inequalities (all terms are ≥ 0) gives w_{M₁}(x₂) w_{M₂}(x₁) ≤ w_{M₁}(x₁) w_{M₂}(x₂). If all four w's are positive
then all eight binomial coefficients are positive and both inequalities are strict. ∎

**Fact 2 (one-step difference; eq. (27) of Bartroff–Lorden–Wang).** For 0 ≤ M < N and integers 0 ≤ c ≤ d ≤ n,

    (N − M) · [P_{M+1}([c, d]) − P_M([c, d])] = (n − c + 1) · P_M(c − 1) − (n − d) · P_M(d).

*Proof.* By Pascal's rule C(M + 1, x) = C(M, x) + C(M, x − 1), and
C(N − M − 1, n − x) = C(N − M, n − x) (N − M − n + x)/(N − M) = C(N − M, n − x + 1) (n − x + 1)/(N − M). Hence

    (N − M) w_{M+1}(x) = (N − M − n + x) w_M(x) + (n − x + 1) w_M(x − 1),

that is, (N − M)[w_{M+1}(x) − w_M(x)] = (n − x + 1) w_M(x − 1) − (n − x) w_M(x). Summing over x = c, …, d
telescopes. ∎

**Fact 3 (exchange; Lemma B.4 of Bartroff–Lorden–Wang).** If S is P_M-maximizing, x ∈ S and y ∈ [n] \ S, then
P_M(x) ≥ P_M(y) and P_M(x) > 0.

*Proof.* P_M(x) > 0 by definition. If P_M(y) > P_M(x), then (S \ {x}) ∪ {y} has the same size as S and larger
probability. ∎

**Fact 4 (Lemma B.5 of Bartroff–Lorden–Wang).** Let M' < M in [N], let [a', b'] be a nonempty P_{M'}-maximizing interval
and [a, b] a nonempty P_M-maximizing interval. If a < a' then b ≥ b'.

*Proof.* Suppose a < a' and b < b'. Then a ∈ [a, b] \ [a', b'] and b' ∈ [a', b'] \ [a, b], with a < b'. By Fact 3,
P_M(a) ≥ P_M(b'), P_M(a) > 0, P_{M'}(b') ≥ P_{M'}(a) and P_{M'}(b') > 0. Fact 1 with (M₁, M₂, x₁, x₂) = (M', M, a, b')
gives P_{M'}(b') P_M(a) ≤ P_{M'}(a) P_M(b'). The left side is positive, so all four probabilities are positive and
the inequality is strict: P_{M'}(b') P_M(a) < P_{M'}(a) P_M(b') ≤ P_{M'}(b') P_M(a), a contradiction. ∎

**Key Lemma.** Let 0 ≤ M' < M ≤ N and let 0 ≤ u ≤ v ≤ n be integers with P_M(u) > 0 and P_M(u) ≥ P_M(v + 1)
(note P_M(n + 1) = 0). Then

    P_M([u, v]) ≥ P_{M'}([u + 1, v + 1]).

*Proof.* Put c = u + 1 and d = min(v + 1, n). Since P_{M'}(n + 1) = 0, the right side equals P_{M'}([c, d]) (an empty
sum, hence 0, if c > d; then there is nothing to prove). Assume c ≤ d. We show that M'' ↦ P_{M''}([c, d]) is
nondecreasing on M' ≤ M'' ≤ M. Let M' ≤ M'' < M.

- If v + 1 ≤ n, so d = v + 1 > u: Fact 1 with (M₁, M₂, x₁, x₂) = (M'', M, u, d) and the hypothesis give
  P_{M''}(d) P_M(u) ≤ P_{M''}(u) P_M(d) ≤ P_{M''}(u) P_M(u); dividing by P_M(u) > 0, P_{M''}(d) ≤ P_{M''}(u).
  By Fact 2, since n − d ≥ 0,

      (N − M'') [P_{M''+1}([c, d]) − P_{M''}([c, d])] = (n − u) P_{M''}(u) − (n − d) P_{M''}(d)
                                                     ≥ (d − u) P_{M''}(u) ≥ 0.

- If v = n, so d = n: by Fact 2 the difference is (n − u) P_{M''}(u)/(N − M'') ≥ 0.

Hence P_M([c, d]) ≥ P_{M'}([c, d]). Finally P_M([u, v]) − P_M([u + 1, v + 1]) = P_M(u) − P_M(v + 1) ≥ 0, and
P_M([u + 1, v + 1]) = P_M([c, d]). Therefore P_M([u, v]) ≥ P_M([c, d]) ≥ P_{M'}([c, d]) = P_{M'}([u + 1, v + 1]). ∎

**Proof of Theorem 1(a).** Both intervals have probability at least 1 − α > 0, so they are nonempty. Suppose, for
contradiction, that a ≤ a' − 2. By Fact 4, b ≥ b'. Put u = a + 1 and v = b.
Then u ≤ a' − 1 < a' ≤ b' ≤ b = v, so 0 ≤ u ≤ v ≤ n and u ∈ [a, b]. Since [a, b] is P_M-maximizing, P_M(u) > 0,
and P_M(u) ≥ P_M(v + 1): if v + 1 ≤ n this is Fact 3 (as v + 1 ∉ [a, b]), and if v = n then P_M(v + 1) = 0.
The Key Lemma gives

    P_M([a + 1, b]) ≥ P_{M'}([a + 2, b + 1]) ≥ P_{M'}([a', b']) ≥ 1 − α,

where the middle inequality holds because a + 2 ≤ a' and b' ≤ b + 1, so [a', b'] ⊆ [a + 2, b + 1].
But [a + 1, b] ⊆ [n] has fewer points than [a, b], which contradicts the α optimality of [a, b] for M. ∎

**Proof of Theorem 1(b).** Reflection. Since w_M(x) = w_{N−M}(n − x), we have P_M(S) = P_{N−M}(n − S) for
S ⊆ [n], where n − S = {n − s : s ∈ S}; the map S ↦ n − S preserves cardinality, so S is level-α, α optimal or
P_M-maximizing for M if and only if n − S is so for N − M. Under the hypotheses of (b), [n − b, n − a] is a level-α,
P_{N−M}-maximizing interval for N − M, and [n − b', n − a'] is α max optimal for N − M', with N − M < N − M'.
Part (a) applied to this pair gives n − b' ≥ (n − b) − 1, that is, b' ≤ b + 1. ∎

## 4. Remarks

1. The proof uses nothing about how ties are broken or about the range of M, so the statement is stronger than the
   conjecture as posed for Algorithm 1 on [⌊N/2⌋].
2. Consequently, in Theorem 3.1 the sets are 𝓜_a = {M : a_M = ā_M − 1} and 𝓜_b = {M : b_M = b̲_M + 1}, and every
   adjusted interval is the original one moved by at most one point.
3. The argument for (a) also shows where a shift of one can come from: with a = a' − 1 the Key Lemma compares
   [a + 1, b] at M with [a + 2, b + 1] at M', which no longer contains a'.

## 5. Computer check (independent of the proof)

Exact integer arithmetic (the probabilities P_M(x) share the denominator C(N, n), so only the integers w_M(x) are
needed). Every α ∈ (0, 1) is covered, because the
intervals depend on α only through the position of (1 − α)·C(N, n) among the finitely many partial sums that occur;
between two consecutive such values ("a cell") nothing changes.

| Program | What it checks | Range | Outcome |
|---|---|---|---|
| `code/shift_search.c` (C, GMP) | maximum shift, all n and all α, five variants | N ≤ 420: 88,410 pairs (N, n), 651,254,209 cells | maximum shift 1; 16,224,075 cells (2.5%) have a shift of 1; the smallest N with a shift is 22 |
| `code/shift_bruteforce.py` (Python integers; enumerates all windows from the definition) | the same quantities | N ≤ 90 | identical to the C output for every N |
| `code/key_lemma_check.py` | the Key Lemma and Theorem 1, every instance | N ≤ 36 | no failure |
| `code/rcheck.R`, `code/rdiag.py` | the authors' R package hyperMCI 0.1.0 (github.com/bartroff792/hyper, commit 00986b6) against exact arithmetic | N ≤ 60, α ∈ {0.2, 0.1, 0.05, 0.025, 0.01, 0.001}: 10,944 tables | maximum shift 1; all differences from exact arithmetic are floating-point effects |

The five variants are: Algorithm 1 tie-breaking on 𝓜 = [⌊N/2⌋] and on [N]; the worst case over all α max optimal
collections on [⌊N/2⌋] and on [N]; and the two sequential passes of the authors' R function `AO`. All five give the
same count of cells with a shift.

The R package sums floating-point probabilities, so its table of α max optimal intervals differs from exact
Algorithm 1 in 163 entries of the 10,944 tables: 127 exact ties that rounding resolves the other way (both answers
are α max optimal) and 36 cases where the exact interval has probability exactly 1 − α and the rounded sum falls
just below it, so that one more point is taken (for example N = 5, n = 2, α = 0.1, M = 2, where P_2([0, 1]) = 9/10).

## 6. Formalization in Lean 4

The main theorem and corollary are formalized in Lean 4 (sorry-free; standard axioms): Lean v4.36.0 with Mathlib
(commit fc4f59e), in `lean/`. Every ingredient is proved there from Mathlib, none is assumed: the hypergeometric
probability mass function (with the lemmas that it sums to 1 and has the support stated in Section 1), the
definitions of Section 1, Fact 1 with its strict part, Fact 2 (eq. (27) of Bartroff–Lorden–Wang) for c ≥ 1 and for
c = 0, Fact 3, Fact 4 (their Lemma B.5), the Key Lemma, Theorem 1(a) and (b) (`one_point_shift`) and Corollary 2
(`conjecture`, `shifts_le_one`). `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`
(`lean/axioms.txt`); `lean/README.md` maps each statement of this note to its Lean name.

The formalization follows Section 3 step by step and found no gap in it. It does show that some hypotheses are not
used: Theorem 1 needs only α < 1 and M ≤ N (the conditions N ≥ 1, 1 ≤ n ≤ N and α > 0 play no role), and
Corollary 2 holds for every finite index set 𝓜 ⊆ [N], consecutive or not.

Not formalized: Theorem 3.1 of Bartroff–Lorden–Wang itself (that the shifted intervals are α optimal with
nondecreasing endpoints), their Algorithm 1 and Lemmas 4.1 and B.3, and the example N = 22, n = 4 of Section 2.

Whether the Lean definitions and statements say what this note and the paper say was checked, in fresh contexts,
by GPT-6.2 Astra and Gemini 4 Neon; both answered that they do (`referees/`).

## References

- J. Bartroff, G. Lorden, L. Wang. Optimal and fast confidence intervals for hypergeometric successes.
  The American Statistician 77(2) (2023) 151–159. doi:10.1080/00031305.2022.2128421. arXiv:2109.05624.
- M. F. Schilling, A. Stanley. A new approach to precise interval estimation for the parameters of the hypergeometric
  distribution. Communications in Statistics – Theory and Methods 51(1) (2022) 29–50.
  doi:10.1080/03610926.2020.1737879.
