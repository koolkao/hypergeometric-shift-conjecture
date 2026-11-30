# Referee reports (machine referees, fresh contexts)

- `prompt-r1.txt`: the exact prompt (Sections 1–3 of `NOTE-r1.md`; no computer evidence, no framing).
- `NOTE-r1.md`: the version they read.
- `astra-r1.md`: GPT-6.2 Astra (`codex exec -m gpt-6.2-astra -c model_reasoning_effort=high -s read-only`), 30 Nov 2026. Verdict: CORRECT.
- `gemini-r1.md`: Gemini 4 Neon (`agy --mode plan --model gemini-4-neon-high`, no tools, empty folder), 30 Nov 2026. Verdict: CORRECT.

Changes made to `NOTE.md` after the reports (wording only, all requested by the referees): "nonempty" and "in [N]"
in Fact 4; the first sentence of the proof of Theorem 1(a); integer ranges in Corollary 2; the cases M'' = M and
"shifts ≥ 0" in the proof of Corollary 2; pointers to the authors' Lemmas 4.1 and B.3; one redundant parenthesis
removed.

## Lean formalization: statement fidelity (30 Nov 2026)

- `prompt-lean-fidelity.txt`: the exact prompt (Definition 3.1 and Theorem 3.1 of the paper, Sections 1–3 of
  `NOTE.md`, the two Lean files, the `#print axioms` output). The question was only whether the Lean definitions and
  statements say what the note and the paper say; the proofs are checked by Lean.
- `astra-lean-fidelity.md`: GPT-6.2 Astra (same command as above). Verdict: FAITHFUL.
- `gemini-lean-fidelity.md`: Gemini 4 Neon (same command as above). Verdict: FAITHFUL.

Remarks from both, none requiring a change: the Lean pmf lives on ℕ and the note's on ℤ (the c = 0 case of Fact 2
is a separate lemma); `exchange` is the direction of the paper's Lemma B.4 that the note uses; `main_a`, `main_b`
and `shifts_le_one` have weaker hypotheses than the note (vacuous for n > N); Theorem 3.1 of the paper, Algorithm 1
and the N = 22 example are outside the formalization.
