# humanfia/math

Machine-checked mathematical proofs formalized in Lean 4.

## Contents

### Erdős Problems (`erdos/`)

| Problem | Directory | Result | Toolchain | Verification |
|---|---|---|---|---|
| [Erdős Problem #197](erdos/erdos_197/README.md) | `erdos/erdos_197/` | Disproof: `ℕ` cannot be partitioned into two sets each admitting a permutation without monotone 3-term arithmetic progressions (`erdos_197` in `Challenge.lean` / `Solution.lean`). | Lean `v4.36.0` + Mathlib (`fc4f59e5`) | 323 `.lean` files, 0 `sorry`, 0 `native_decide`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), verified by both Lean 4 kernel and `nanoda`. |
| [Erdős Problem #352](erdos/erdos_352/README.md) | `erdos/erdos_352/` | Proof: there is an absolute constant $C > 0$ such that every measurable planar set $A \subseteq \mathbb{R}^2$ avoiding triangles of area $a > 0$ satisfies $|A| \le Ca$; in particular every measurable planar set of large enough measure contains a unit-area triangle. | Lean `v4.35.0-rc3` + Mathlib `v4.35.0-rc3` | 109 `.lean` files, 0 `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). |

## Quick Verification

### Erdős #197
```bash
cd erdos/erdos_197
lake exe cache get
lake build Solution
```

### Erdős #352
```bash
cd erdos/erdos_352
lake exe cache get
lake build
```
