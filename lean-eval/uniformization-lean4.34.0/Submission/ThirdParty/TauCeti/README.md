# TauCeti Riemann-mapping backport

This directory contains the minimum transitive source closure needed for the Riemann-mapping
theorem and its open-partial-homeomorphism packaging.

- Upstream: `https://github.com/TauCetiProject/TauCeti.git`
- Snapshot: `6efdf55ff8a3cf3a99c5726c7fae5144180b1986`
- License: Apache-2.0; the upstream license is retained as `LICENSE` and every Lean file retains
  its original header.
- Original paths: every local `Analysis/.../*.lean` file came from the corresponding upstream
  `TauCeti/Analysis/.../*.lean` path.

Compatibility changes for this repository's pinned Lean 4.33/mathlib snapshot are mechanical:

1. module imports use the local `Submission.ThirdParty.TauCeti` prefix;
2. `ite_eq_left`/`ite_eq_right` and dependent counterparts use their Lean 4.33 names
   `if_pos`/`if_neg` and `dif_pos`/`dif_neg`;
3. `Mathlib.Basic.Complex.BigOperators` uses its pinned path
   `Mathlib.Data.Complex.BigOperators`;
4. two logarithmic-derivative lemmas use the pinned names `logDeriv_mul` and `logDeriv_div`; and
5. one `MeromorphicOn.fun_sum` proof uses the pinned theorem's earlier callback arity.

No theorem statement or mathematical argument from the upstream files was changed.
