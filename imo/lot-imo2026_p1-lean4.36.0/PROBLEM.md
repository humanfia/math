# Task: Prove the theorem of `Challenge.lean`. (IMO 2026 Problem 1, LOT id `imo2026_p1`)

Fill the 5 holes of `imo2026_p1` in `Submission.lean`. The frozen statement is in `Challenge.lean`, its
vocabulary (and the problem text, as a comment) in `ChallengeDeps.lean`. Read `README.md`,
`Challenge.lean`, `ChallengeDeps.lean` and `holes.json` first.

## Holes

| # | Kind | Challenge name | Fill in `Submission.lean` as |
|---|---|---|---|
| 1 | theorem | `statement_a_termination` | `Submission.statement_a_termination` |
| 2 | theorem | `statement_a_unique_large` | `Submission.statement_a_unique_large` |
| 3 | theorem | `statement_b_invariance` | `Submission.statement_b_invariance` |
| 4 | theorem | `terminal_value_eq_Mval` | `Submission.terminal_value_eq_Mval` |
| 5 | theorem | `Mval_gt_one` | `Submission.Mval_gt_one` |

`config.json` lists the theorem the comparator checks. The starter `Submission.lean` already declares
the holes under `namespace Submission`, with `sorry`: replace them. Keep each hole's name, binders (in this
order) and type exactly as written: `Solution.lean` restates the challenge and takes the hole from
`Submission`, and the comparator checks that its statement is the challenge's. Helper modules go in
`Submission/*.lean` (for example the existing `Submission/Helpers.lean`).

## Rules

- Toolchain is pinned: Lean v4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
  Do not change `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and do not run
  `lake update` or `lake exe cache get`.
- Everything except `Submission.lean` and `Submission/` is protected and must stay byte-identical.
  Do not add `.lean` files anywhere else.
- Only `Submission.lean` and `.lean` files under `Submission/` with plain names (letters, digits, `_`)
  are taken from your checkout. No symbolic links anywhere in the repository (`.lake/` excepted).
- No `sorry`, `admit`, new axioms, `native_decide`, or other unsafe mechanisms. Only `propext`,
  `Quot.sound` and `Classical.choice` are permitted (checked transitively). For the root check no
  `sorry` may remain anywhere in the Submission sources.
- No IO, compile-time evaluation or command elaboration from text (`#eval`, `run_cmd`, `include_str`,
  `elabCommand`, ...), nor `unsafe`, `implemented_by` or `extern`.
- A fresh checkout has no `.lake/`. Before building in one, link the prebuilt Mathlib instead of
  downloading it: `mkdir -p .lake && ln -s <scratch>/zy-imo/deps/mathlib-prebuilt/.lake/packages .lake/packages` (read-only), then
  `lake build Submission` / `lake build Solution`.
- Child theorems of a decomposition are checked as `Submission.<lean_name>` against their frozen
  type, elaborated in a file that imports exactly `Mathlib` and what `imports.txt` lists
  (`import ChallengeDeps`), with no `open` or `namespace`, and with `autoImplicit` off. Write fully
  qualified names (the vocabulary lives in `(top level)`) and bind every variable; do not
  mention `Submission` declarations. A lemma declared as `Submission.foo` has `lean_name` `foo`.

## Acceptance

`bash <trusted>/imo2026_p1/check.sh <node_id>` exits 0 and prints `Your solution is okay!`. For `root` it
verifies the protected files, scans the Submission sources for forbidden constructs, then runs the
official comparator with `config.json` (theorems `statement_a_termination`, `statement_a_unique_large`, `statement_b_invariance`, `terminal_value_eq_Mval`, `Mval_gt_one`) and the nanoda kernel forced on: statement
equality, transitive axioms, and kernel replay.
