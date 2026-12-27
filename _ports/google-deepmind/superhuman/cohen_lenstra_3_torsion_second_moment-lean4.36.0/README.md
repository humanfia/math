# An Unconditional Linear Upper Bound for the Second Moment of 3-Torsion in Imaginary Quadratic Class Groups — Lean 4 Formalization

This archive contains the standalone, zero-custom-axiom, Mathlib-only Lean 4
(`v4.33.0`) formalization (`Formal/`, package `LatticeBoxSumsF`) proving the
unconditional linear upper bound on the second moment of 3-torsion in imaginary
quadratic class groups, accompanying
[*The second moment of the 3-torsion in class groups of quadratic fields is bounded*](https://github.com/google-deepmind/superhuman/blob/main/cohen_lenstra/second_moment_3_torsion.pdf).

Both the underlying proof and the end-to-end zero-custom-axiom Lean 4
formalization were obtained by the Cogentic harness
([arXiv:2609.40324](https://arxiv.org/abs/2609.40324); Yang Cai, Vineet Gupta,
Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, and Di Wang)
in collaboration with Carlo Pagano (Google DeepMind and Concordia University) as
part of the Discovery Strike effort.

## Main Result & Scope Note

`Cl3SecondMoment.cl3_second_moment_upper` (`Formal/Cl3SecondMoment/T1.lean`,
exported by `Formal/Cl3SecondMoment/Solution.lean`) proves unconditionally with
zero hypotheses that there exists an absolute constant $C > 0$ such that for all
real $X \ge 1$,

$$
\sum_{-D \in \mathcal{F}^-(X)} \bigl(\#\mathrm{Cl}(K_{-D})[3]\bigr)^2 \le C \cdot X,
$$

where $\mathcal{F}^-(X)$ is the finite set of negative fundamental discriminants
$-D$ with $0 < D \le X$.

The proof reduces counting $(\#\mathrm{Cl}(K_{-D})[3])^2$ via the elementary
abelian group identity for 3-torsion to pairs $(-D, H)$ with
$H \le \mathrm{Cl}(K_{-D})[3]$ isomorphic to $(\mathbb{Z}/3\mathbb{Z})^2$,
parametrized by four Minkowski-reduced primitive integral ideals and their cubic
syzygy $\alpha_2 \alpha_3 \alpha_4 = \beta_1^3$. Three degenerate strata
($v_1 = 0$, $M_1 = 0$, and $n_2 n_3 n_4 = 0$) receive power-saving bounds, while
the non-degenerate stratum combines local congruence refinements, archimedean box
geometry and uniform dyadic decay, a self-contained Shiu-type sieve bound in
linear progressions, and an exponential-moment bound for cubic Dirichlet
character sums with effective threshold $B_1 = \exp(2^{100})$.

The first-moment Davenport–Heilbronn upper bound
`Cl3SecondMoment.davenport_heilbronn_upper` is proved unconditionally in
`Formal/Cl3SecondMoment/A_davenport_heilbronn_upper.lean` from the bundled
zero-axiom Davenport–Heilbronn formalization
`Cl3DhN2Lattice.davenport_heilbronn_main` (`Formal/Cl3DhN2Lattice/T1.lean`) via
an explicit ring isomorphism
`ImagQuadField D ≃+* Cl3DhN2Lattice.quadField D`, the induced isomorphism on
rings of integers and ideal class groups, an elementary log-versus-power bound
on $X \ge 2$, and emptiness of $\mathcal{F}^-(X)$ on $1 \le X < 2$.

**Scope note:** This Lean bundle formalizes the unconditional linear upper bound
on the second moment of 3-torsion in imaginary quadratic class groups. Real
quadratic extensions and structural/barrier discussions for higher primes
$\ell \ge 5$ are outside the scope of this formalization.

## Package Composition

All 279 `.lean` files (~151k lines of proof code, with standard Apache 2.0
headers prepended for public release) lie in the transitive import closure of
`Formal.Cl3SecondMoment.Solution` (278 modules plus `Challenge.lean`):

| Namespace / Category | `.lean` files | Notes |
| --- | ---: | --- |
| `Cl3SecondMoment` definitions (`D_*.lean`) | 26 | 4 pure TCB definitions + 22 internal definitions |
| `Cl3SecondMoment` lemmas (`L*.lean`) | 117 | Zero-custom-axiom Mathlib proofs |
| `Cl3SecondMoment` propositions (`P*.lean`) | 5 | Zero-custom-axiom Mathlib proofs |
| `Cl3SecondMoment` main theorem (`T1.lean`) | 1 | Proves `Cl3SecondMoment.cl3_second_moment_upper` |
| `Cl3SecondMoment` bridge (`A_davenport_heilbronn_upper.lean`) | 1 | Discharges `davenport_heilbronn_upper` from `Cl3DhN2Lattice` |
| `Cl3DhN2Lattice` definitions (`D_*.lean`) | 19 | Definitions for first-moment asymptotic |
| `Cl3DhN2Lattice` lemmas (`L_*.lean`) | 101 | Zero-custom-axiom Mathlib proofs |
| `Cl3DhN2Lattice` propositions (`P_*.lean`) | 6 | Zero-custom-axiom Mathlib proofs |
| `Cl3DhN2Lattice` main theorem (`T1.lean`) | 1 | Proves `Cl3DhN2Lattice.davenport_heilbronn_main` |
| Packaging (`Challenge.lean`, `Solution.lean`) | 2 | Standalone Comparator specification and entry point |
| **Total** | **279** | Zero custom axioms; zero `sorry` outside `Challenge.lean` |

## Trust Boundary and SHA-256 Checksums

To audit what is proved, inspect `comparator.json`,
`Formal/Cl3SecondMoment/Challenge.lean`, and the 4 pure `D_*` definition modules
(5 modules total including `Challenge.lean`, with zero custom axioms and zero
`A_*`, `L*`, `P*`, `T*`, or `Cl3DhN2Lattice` imports):

| File | Lines | Bytes | SHA-256 | Role |
| --- | ---: | ---: | --- | --- |
| `comparator.json` | 13 | 300 | `232590a285a3c003a275f7ead9428bd24d181c50fab1f2de47ec567faf8165dd` | `lake comparator` specification (`Cl3SecondMoment.cl3_second_moment_upper`) |
| `Formal/Cl3SecondMoment/Challenge.lean` | 47 | 1,656 | `1f4ab25fb905efd26329608e01a0c80be965da97c90f1f2add0f4e4b46f86f9d` | Headline statement over the 4 pure `D_*` modules |
| `Formal/Cl3SecondMoment/D_cl_torsion.lean` | 81 | 3,176 | `961d067e0875eb66cfa65b1b396295d57c83988b8748e3a7d84761644139de3f` | Class-group torsion subgroup `clTorsion` and `clTorsionCard` |
| `Formal/Cl3SecondMoment/D_imag_quad.lean` | 195 | 8,164 | `8541ea3743e4b7290a6ec3b34c2ea10daed3ab171091d5e010f11ce66c04d367` | Imaginary quadratic field `ImagQuadField` and `NumberField` instance |
| `Formal/Cl3SecondMoment/D_neg_fund_disc.lean` | 34 | 1,084 | `76bfa0fbb79eb2eee333cf1f8c50846dd377cee596c0245e0936a40de0961bcc` | Negative fundamental discriminant predicate `IsNegFundDisc` |
| `Formal/Cl3SecondMoment/D_neg_fund_disc_finset.lean` | 33 | 1,028 | `da8a87217093248329143c81ea62fd7823250f53fda34d6824c6d37f95d38fa7` | Finite set `negFundDiscFinset` of discriminants $0 < D \le X$ |

Key solution, bridge, metadata, and Lake configuration checksums:

| File | Lines | Bytes | SHA-256 | Role |
| --- | ---: | ---: | --- | --- |
| `Formal/Cl3SecondMoment/Solution.lean` | 34 | 1,338 | `865b314c4257a23ec0afb040ed806bdb672aab36b3f64d7480670f048d3c8951` | Entry point exporting `Cl3SecondMoment.cl3_second_moment_upper` |
| `Formal/Cl3SecondMoment/T1.lean` | 391 | 19,312 | `3251ed111cadc164b2dbfbe9c25043175e01747e7587147ac5d00044f9c5d729` | Main theorem module proving `cl3_second_moment_upper` |
| `Formal/Cl3SecondMoment/A_davenport_heilbronn_upper.lean` | 493 | 23,586 | `fe4fc9794d4dc41dd44963aa50e3887053947a95f3a91eb845ab36ca6b2a2320` | Zero-axiom bridge discharging `davenport_heilbronn_upper` |
| `Formal/Cl3DhN2Lattice/T1.lean` | 272 | 14,053 | `f41b2ef3f7d80b686ec21ca18f52fa7b0a61aa6607f793160d00a4ae9c61b765` | Davenport–Heilbronn asymptotic main theorem module |
| `formalization.yaml` | 136 | 5,563 | `b382afe82fdce61e089667d74720746649ec6eb5d88a202016a62a1cefd9a448` | Formalization metadata (`v0.4` schema) |
| `lakefile.toml` | 30 | 890 | `c73e74a625006abecbc3d5656509e4df6e9e3305ffafb77ccbb37373f63a8b35a` | Lake package definition (`LatticeBoxSumsF`) |
| `lake-manifest.json` | 86 | 2,834 | `67daedad0327cff8dd6e8532ce0cc4873fb1f74f5ec231555a36e3812b4af705` | Locked Mathlib dependency revisions |
| `lean-toolchain` | 1 | 25 | `302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b` | Pinned Lean toolchain (`leanprover/lean4:v4.33.0`) |

## Verification Summary

-   **Toolchain & Mathlib pins:** `leanprover/lean4:v4.33.0`, Mathlib commit
    `0df444a360eaa60ab8c11dca51a86af692955474` (pinned in `lakefile.toml` and
    `lake-manifest.json`).
-   **Build, comparator replay & axiom audit:**
    -   Built `Formal.Cl3SecondMoment.Challenge` (5/5 modules) and
        `Formal.Cl3SecondMoment.Solution` (278/278 modules) from scratch with 0
        errors and 0 `sorry` outside `Challenge.lean`.
    -   Passed fresh-kernel `comparator` replay (`enable_nanoda: false`, exit 0,
        20,964 challenge constants, 87,552 solution constants, 65,972
        solution/inductive declarations, 54,803 replayed theorems).
    -   Comment- and string-stripped scan across all 279 `.lean` files confirms
        0 `axiom`, 0 `sorryAx`, 0 `admit`, 0 `native_decide`, 0 `unsafe`, 0
        `extern`, 0 `implemented_by`, 0 `opaque`, and 0 `partial`, and 0 `sorry`
        outside `Formal/Cl3SecondMoment/Challenge.lean`.
    -   `#print axioms Cl3SecondMoment.cl3_second_moment_upper` reports strictly
        the three standard Lean axioms:

```text
'Cl3SecondMoment.cl3_second_moment_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Build and Verification Commands

```bash
lake exe cache get
LEAN_NUM_THREADS=16 LEAN_IMPORT_WORKERS=4 lake build Formal.Cl3SecondMoment.Challenge Formal.Cl3SecondMoment.Solution
lake env lean --stdin <<< 'import Formal.Cl3SecondMoment.Solution
#print axioms Cl3SecondMoment.cl3_second_moment_upper'
LEAN_NUM_THREADS=16 LEAN_IMPORT_WORKERS=4 lake comparator --config comparator.json
```

## Contents

-   `Formal/` — 279 Lean 4.33.0 modules.
-   `comparator.json` and `formalization.yaml` — Comparator specification and
    `formalization.yaml` (`v0.4`) metadata.
-   `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` — Standalone
    Lake configuration and pins.
-   `LICENSE` — Apache License, Version 2.0.
-   `CONTRIBUTING.md` — Contribution guidelines and CLA information.

## License and Disclaimer

Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License"); you may not use
this file except in compliance with the License. You may obtain a copy of the
License at https://www.apache.org/licenses/LICENSE-2.0.

Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied. See the License for the
specific language governing permissions and limitations under the License.

This is not an official Google product.
