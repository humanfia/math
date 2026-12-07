# `oai_284_quartic_randomized_quantum_query`

A Nearly Quartic Separation Between Randomized and Quantum Query Complexity

- Problem ID: `oai_284_quartic_randomized_quantum_query`
- Test Problem: no
- Submitter: (formalised statement, generated for the LOT experiment)
- Source: OpenAI, `A Nearly Quartic Separation Between Randomized and Quantum Query Complexity`, October 5, 2026. Lower-bound half of Theorem 1.1: for every `α < 4` there is no constant `C` with `R(f) ≤ C (1 + Q(f))^α` for all total Boolean functions `f`. Trusted definitions of `R` (bounded-error randomized query complexity) and `Q` (bounded-error quantum query complexity, standard oracle) are in `ChallengeDeps.lean`; see `../FIDELITY.md`.

Do not modify `Challenge.lean` or `Solution.lean`. Those files are part of the
trusted benchmark and fixed by the repository.

Write your solution in `Submission.lean` and any additional local modules under
`Submission/`.

Participants may use declarations from the existing Mathlib imports. Broadening
the import header (especially to `import Mathlib`) can change elaboration of the
fixed statement; any added import must leave `lake build Solution` green. Helper
code not available through compatible imports must be inlined into the workspace.

Multi-file submissions are allowed through `Submission.lean` and additional local
modules under `Submission/`.

`lake test` runs comparator for this problem. The command expects a comparator
binary in `PATH`, or in the `COMPARATOR_BIN` environment variable.
