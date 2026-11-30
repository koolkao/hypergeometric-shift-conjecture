# Referee reports (machine referees, fresh contexts)

- `prompt-r1.txt`: the exact prompt (Sections 1–3 of `NOTE-r1.md`; no computer evidence, no framing).
- `NOTE-r1.md`: the version they read.
- `astra-r1.md`: GPT-6.2 Astra (`codex exec -m gpt-6.2-astra -c model_reasoning_effort=high -s read-only`), 30 Nov 2026. Verdict: CORRECT.
- `gemini-r1.md`: Gemini 4 Neon (`agy --mode plan --model gemini-4-neon-high`, no tools, empty folder), 30 Nov 2026. Verdict: CORRECT.

Changes made to `NOTE.md` after the reports (wording only, all requested by the referees): "nonempty" and "in [N]"
in Fact 4; the first sentence of the proof of Theorem 1(a); integer ranges in Corollary 2; the cases M'' = M and
"shifts ≥ 0" in the proof of Corollary 2; pointers to the authors' Lemmas 4.1 and B.3; one redundant parenthesis
removed.
