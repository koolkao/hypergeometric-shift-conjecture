# Lean 4 formalization

Theorem 1 and Corollary 2 of [`../NOTE.md`](../NOTE.md), with every ingredient proved from Mathlib: no `sorry`,
no `native_decide`, no added axioms. Lean v4.36.0, Mathlib commit `fc4f59e` (pinned in `lakefile.toml` and
`lake-manifest.json`).

    lake exe cache get      # prebuilt Mathlib
    lake build
    lake env lean Check.lean    # prints the axioms; expected output is in axioms.txt

| NOTE.md | Lean (namespace `HypergeomShift`) | File |
|---|---|---|
| w_M(x), P_M(x), P_M(S) | `W`, `pmf`, `prob` | `HypergeomShift/Basic.lean` |
| P_M sums to 1; support of P_M | `prob_univ`, `pmf_pos_iff` | Basic |
| level-α, α optimal, P_M-maximizing, α max optimal (Definition 3.1 of the paper) | `IsLevel`, `IsAlphaOptimal`, `IsMaximizing`, `IsAlphaMaxOptimal` | Basic |
| Fact 1 (total positivity), with its strict part | `choose_tp2`, `choose_tp2_strict`, `W_tp2`, `pmf_tp2`, `pmf_tp2_strict` | Basic |
| Fact 2 (one-step difference; eq. (27) of the paper), cases c ≥ 1 and c = 0 | `prob_succ_sub`, `prob_succ_sub_zero` | Basic |
| Fact 3 (exchange; Lemma B.4, the direction used) | `exchange` | `HypergeomShift/Main.lean` |
| Fact 4 (Lemma B.5) | `lemma_B5` | Main |
| Key Lemma | `key_lemma` | Main |
| Theorem 1(a), 1(b); both with the note's hypotheses | `main_a`, `main_b`; `one_point_shift` | Main |
| ā_M, b̲_M (eq. (3) of the paper) | `aBar`, `bLow` | Main |
| Corollary 2 (the conjecture) | `shifts_le_one` (any finite 𝓜 ⊆ [N]), `conjecture` (𝓜 = {lo, …, hi}, the note's hypotheses) | Main |
| the weights quoted for N = 22, n = 4 | `HypergeomShift/Sanity.lean` | Sanity |

Conventions. Everything is indexed by natural numbers: `[n]` is `Finset.range (n + 1)` and `[a, b]` is
`Finset.Icc a b`. `W N n M x` is `C(M, x) · C(N − M, n − x)` for `x ≤ n` and `0` for `x > n` (the guard is needed
because natural-number subtraction is truncated). "a ≥ a' − 1" is stated as `a' ≤ a + 1`. `pmf` and `prob` take
values in `ℝ`, and so does α.

What the formalization showed about the hypotheses: `main_a`, `main_b` and `shifts_le_one` need only α < 1 and
M ≤ N; the conditions N ≥ 1, 1 ≤ n ≤ N and α > 0 are not used (for n > N the statements are vacuous), and the index
set 𝓜 need not consist of consecutive integers.

Not formalized: Theorem 3.1 of Bartroff–Lorden–Wang itself (that the shifted intervals are α optimal with
monotone endpoints; that is their theorem, not ours), their Algorithm 1, and the N = 22 example showing that a
shift of one occurs.

Statement fidelity (do the Lean definitions and statements say what the note and the paper say?) was checked in
fresh contexts by GPT-6.2 Astra and Gemini 4 Neon; both answered FAITHFUL. Prompt and reports:
`../referees/prompt-lean-fidelity.txt`, `../referees/astra-lean-fidelity.md`, `../referees/gemini-lean-fidelity.md`.
