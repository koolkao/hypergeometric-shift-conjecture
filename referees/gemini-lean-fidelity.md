FAITHFUL

All definitions, auxiliary results, the main theorem (`main_a`, `main_b`, `one_point_shift`), and the corollary (`shifts_le_one`, `conjecture`) faithfully formalize the mathematical note and Definition 3.1 / eq. (3) of Bartroff–Lorden–Wang (2023). No substantive discrepancies, vacuity traps, truncation bugs, or hidden assumptions were found.

### Item-by-item verification and minor differences

1. **`W`, `pmf`, `prob` (Hypergeometric distribution)**
   - **Exact match on the intended domain (`M ≤ N`, `n ≤ N`, `x ∈ ℕ`).** `W N n M x` guards `x ≤ n` before computing `M.choose x * (N - M).choose (n - x)`, preventing the `ℕ`-truncation trap where `n - x = 0` for `x > n` would yield `M.choose x * 1`. `Nat.choose m j = 0` for `j > m` matches the note's convention, and `pmf` divides by `(N.choose n : ℝ)` (strictly positive when `n ≤ N`). Argument order `(N, n, M, x)` is consistent across all definitions and lemmas, and `W_sum`, `prob_univ`, `pmf_pos_iff`, and `pmf_eq_zero_of_gt` independently confirm the distribution and its support `max(0, M + n - N) ≤ x ≤ min(n, M)`.
   - *Minor remark (`W`, `pmf`):* `x` has type `ℕ` rather than `ℤ`. Does not matter: acceptance sets lie in `[n] = {0, …, n}`, negative `x` makes both sides of Fact 1 zero, and the `c = 0` (`c - 1 = -1`) case of Fact 2 is handled explicitly by `prob_succ_sub_zero`.
   - *Minor remark (`pmf` when `n > N`):* If `n > N`, `N.choose n = 0` gives `pmf = 0` in Lean (division by zero evaluates to `0`). Does not matter: `one_point_shift`, `conjecture`, `prob_univ`, and `pmf_pos_iff` require `n ≤ N`; the versions omitting `n ≤ N` (`main_a`, `main_b`, `shifts_le_one`) simply hold vacuously when `n > N` (since `1 - α > 0` makes `IsLevel` unsatisfiable) and non-vacuously for `n ≤ N`.

2. **`IsLevel`, `IsAlphaOptimal`, `IsMaximizing`, `IsAlphaMaxOptimal` vs. Definition 3.1**
   - **Exact match.** `[n]` is `Finset.range (n + 1)` and intervals `[a, b]` are `Finset.Icc a b`. Quantifiers (`∀ T : Finset ℕ, T ⊆ range (n + 1) → ...`, ranging over arbitrary subsets of `[n]`, not just intervals), cardinalities, positivity (`0 < pmf N n M x`), and strict vs. non-strict inequalities match Definition 3.1 of the paper and Section 1 of the note verbatim.
   - *Minor remark (`IsMaximizing`):* Definition 3.1.2 of the paper leaves `S* ⊆ [n]` implicit from the surrounding context ("subsets of `[n]`"), while the note and Lean state `T ⊆ range (n + 1)` explicitly. Even without `T ⊆ range (n + 1)`, the condition is equivalent because `|T| = |S| ≤ n + 1` and points outside `[n]` have probability `0`.
   - *Minor remark (`Icc a b` when `a > b`):* `Finset.Icc a b = ∅` when `a > b`. Does not matter: in `main_a`, `main_b`, `one_point_shift`, `shifts_le_one`, and `conjecture`, `IsLevel` with `α < 1` forces `prob ≥ 1 - α > 0`, hence `Icc a b` is nonempty (`a ≤ b`) and `b ≤ n`; in `lemma_B5`, nonemptiness (`a' ≤ b'`, `a ≤ b`) is explicitly assumed.

3. **`main_a`, `main_b`, `one_point_shift` vs. Theorem 1**
   - **Exact match (with strictly weaker hypotheses in `main_a`/`main_b`).**
     - Roles of `M' < M ≤ N`, `[a', b']` (for `M'`), and `[a, b]` (for `M`) match Theorem 1(a) and 1(b) in both direction and optimality predicates (`IsLevel` + `IsMaximizing` vs. `IsAlphaMaxOptimal`).
     - Conclusions `a' ≤ a + 1` and `b' ≤ b + 1` in `ℕ` are equivalent to the integer inequalities `a ≥ a' - 1` and `b' ≤ b + 1`, avoiding truncated subtraction.
     - Hypotheses are satisfiable (non-vacuous).
   - *Minor remark (`main_a`, `main_b`):* These drop the unused paper hypotheses `1 ≤ N`, `1 ≤ n`, `n ≤ N`, `0 < α` (keeping only `α < 1`, `M' < M`, `M ≤ N`). Harmless — strictly stronger statements; `one_point_shift` also restates Theorem 1 with all paper hypotheses included.

4. **`aBar`, `bLow`, `shifts_le_one`, `conjecture` vs. eq. (3) of Theorem 3.1 and Corollary 2**
   - **Exact match.**
     - `aBar 𝓜 a M hM` takes `sup'` of `a` over `𝓜.filter (· ≤ M)` (nonempty via `M ∈ 𝓜`), matching `ā_M = max_{M' ∈ 𝓜, M' ≤ M} a_{M'}`.
     - `bLow 𝓜 b M hM` takes `inf'` of `b` over `𝓜.filter (M ≤ ·)` (nonempty via `M ∈ 𝓜`), matching `b̲_M = min_{M' ∈ 𝓜, M' ≥ M} b_{M'}`.
     - `shifts_le_one` states `a M ≤ aBar ... ≤ a M + 1` and `bLow ... ≤ b M ≤ bLow ... + 1`, which says exactly that both shifts lie in `{0, 1}`.
     - `conjecture` uses `ℕ`-subtraction (`aBar ... - a M ≤ 1` and `b M - bLow ... ≤ 1`), **paired** in the same conjunction with `a M ≤ aBar ...` and `bLow ... ≤ b M`; because those inequalities hold, neither subtraction truncates, so the conclusion is equivalent to `0 ≤ ā_M - a_M ≤ 1` and `0 ≤ b_M - b̲_M ≤ 1` in `ℤ`.
   - *Minor remark (`shifts_le_one` generality):* Generalizes `𝓜` from consecutive integers to an arbitrary `Finset ℕ` with `∀ M ∈ 𝓜, M ≤ N` (and omits unused `1 ≤ N`, `1 ≤ n`, `n ≤ N`, `0 < α`). Harmless — strictly stronger, and `conjecture` specializes back to `Icc lo hi` with `hi ≤ N` and all paper hypotheses.
   - *Minor remark (`a b : ℕ → ℕ`):* Representing `{[a_M, b_M] : M ∈ 𝓜}` by total functions `ℕ → ℕ` instead of functions on `𝓜` is harmless since `hopt`, `aBar`, and `bLow` only evaluate `a`, `b` on `𝓜`.

5. **Auxiliary results (Facts 1–4 and Key Lemma)**
   - **All five are genuinely proved (no `axiom`, `sorry`, or hidden assumptions; `#print axioms` shows only `[propext, Classical.choice, Quot.sound]`) and match the note:**
     - `pmf_tp2` & `pmf_tp2_strict` (Fact 1): `pmf_tp2` matches verbatim (on `ℕ`). `pmf_tp2_strict` assumes `0 < pmf N n M₁ x₂ * pmf N n M₂ x₁` instead of "all four probabilities are positive"; this is logically equivalent via `pmf_tp2` (and strictly easier to invoke).
     - `prob_succ_sub` & `prob_succ_sub_zero` (Fact 2 / eq. (27)): Together cover all `0 ≤ c ≤ d ≤ n` (`c = u + 1 ≥ 1` with `u ≤ d ≤ n`, and `c = 0` with `d ≤ n`). All subtractions in the identity are in `ℝ`, so no truncation occurs. Note `prob_succ_sub` allows `u = d` (empty interval), which is slightly more general and harmless.
     - `exchange` (Fact 3 / Lemma B.4): Matches `P_M(y) ≤ P_M(x)` for `x ∈ S` and `y ∈ [n] \ S`.
       - *Minor remark:* The note's Fact 3 also restates `P_M(x) > 0` in its conclusion, whereas Lean omits it from `exchange` because it is already a direct conjunct of `IsMaximizing` (`hS.2.1 x hx`). Does not matter.
     - `lemma_B5` (Fact 4 / Lemma B.5): Exact match (`M' < M ≤ N`, nonempty maximizing intervals `Icc a' b'` and `Icc a b`, `a < a' → b' ≤ b`).
     - `key_lemma` (Key Lemma): Exact match (`M' < M ≤ N`, `u ≤ v ≤ n`, `0 < pmf N n M u`, `pmf N n M (v + 1) ≤ pmf N n M u` → `prob N n M' (Icc (u + 1) (v + 1)) ≤ prob N n M (Icc u v)`).

6. **Accuracy of the claim "the main theorem and corollary of the note are formalized in Lean 4 (sorry-free; standard axioms)"**
   - **Accurate and not misleading.**
   - *Minor scope remarks (not discrepancies with the claim as stated):*
     - Theorem 3.1 of Bartroff–Lorden–Wang itself (disjointness of `M_a`, `M_b` and α-optimality/monotonicity of the adjusted intervals) is background from the paper rather than a result of the note, and is not formalized here.
     - The tightness/sharpness example at the end of Section 2 (`N = 22, n = 4`, shift `= 1`) and the remark on Algorithm 1 / reflected collections are not formalized.
