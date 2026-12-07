# `oai_332_metric_markov_cotype_l1`

Metric Markov Cotype Two of ℓ₁

- Problem ID: `oai_332_metric_markov_cotype_l1`
- Test Problem: no
- Source: OpenAI, `Metric Markov Cotype Two of ℓ₁` (October 5, 2026), OpenAI math release
  (paper family 332). Statement formalised from Theorem 1.2 of the paper, with
  Definition 1.1 (Mendel--Naor metric Markov cotype two).

The real Banach space ℓ₁ has metric Markov cotype two with constant `C = 12√21`
(`C² = 3024`), i.e. `N₂(ℓ₁) ≤ 12√21`: for every `n, t ≥ 1`, every probability vector
`π` on `Fin n`, every row-stochastic matrix `A` reversible with respect to `π`, and
every `x : Fin n → ℓ₁`, there exist `y : Fin n → ℓ₁` with

```
∑_i π_i ‖x_i - y_i‖₁² + t ∑_{i,j} π_i a_ij ‖y_i - y_j‖₁²
  ≤ C² ∑_{i,j} π_i ((1/t) ∑_{s=1}^t A^s)_ij ‖x_i - x_j‖₁².
```

This answers a question of Mendel and Naor and, via their extension theorem, resolves
Ball's Lipschitz extension problem (Hilbert space → ℓ₁).

Do not modify `Challenge.lean` or `Solution.lean`. Those files are part of the
trusted benchmark and fixed by the repository.

Write your solution in `Submission.lean` and any additional local modules under
`Submission/`.

Participants may use declarations from the existing Mathlib imports. Broadening
the import header can change elaboration of the fixed statement; any added import
must leave `lake build Solution` green. Helper code not available through
compatible imports must be inlined into the workspace.

Multi-file submissions are allowed through `Submission.lean` and additional local
modules under `Submission/`.

`lake test` runs comparator for this problem. The command expects a comparator
binary in `PATH`, or in the `COMPARATOR_BIN` environment variable.
