# Chapter-by-chapter formalization report

**Snapshot:** 2026-10-03 02:57:23 UTC  
**Lean toolchain:** `4.35.0-rc3`  
**Sources:** `Simon-gmt new.pdf`, `master207A.tex`, `master207B.tex`

This report distinguishes source completion from implementation volume. A Lean
file or many checked lines do not by themselves complete a source chapter.

For the Simon book, **evidence-complete** means a ledger item is classified as
`proved`, `defined`, `covered-by-mathlib`, or `source-erratum`. Cross-references
and expository items are reconciled but are not counted as new formal proofs.
For the GC TeX files, the denominator is the literal number of `definition`,
`lemma`, `proposition`, `theorem`, and `corollary` environments in that chapter.

## 1. Simon GMT book

### Overall ledger

| Classification | Items |
|---|---:|
| Proved | 131 |
| Defined | 52 |
| Covered by Mathlib | 2 |
| Source erratum resolved | 12 |
| Cross-reference | 59 |
| Expository | 6 |
| Partial | 28 |
| Unreviewed | 206 |
| **Total** | **496** |

- Evidence-complete: **197/496 = 39.72%**.
- Finally classified, including cross-references and exposition:
  **262/496 = 52.82%**.
- Mathematically unfinished: **234/496 = 47.18%** (`partial` plus
  `unreviewed`).

### Per-chapter ledger

| Chapter | Evidence-complete | Cross-ref./expository | Partial | Unreviewed | Current state |
|---|---:|---:|---:|---:|---|
| 1. Basic notions, Hausdorff measure, densities, Radon measures | **70/70 (100%)** | 0 | 0 | 0 | Every current ledger row has proof/definition/Mathlib/erratum evidence; final chapter-level source audit is still required before changing every section manifest to `complete`. |
| 2. Lipschitz and BV functions; area/coarea | **33/79 (41.77%)** | 4 | 2 | 40 | Area formula §3 is complete; linear and projection coarea are proved. BV compactness, nonlinear coarea, Sard, and the full Whitney-dependent C¹ approximation route remain. |
| 3. Rectifiable sets and finite perimeter | **12/40 (30.00%)** | 10 | 1 | 17 | Core definitions, disjoint rectifiable covers, tangent uniqueness, and rectifiable/purely-unrectifiable decomposition are present. Converse structure results and De Giorgi theory remain. |
| 4. Varifolds | **38/57 (66.67%)** | 2 | 3 | 14 | Stationary monotonicity, density consequences, support theorem, local Poincaré and Sobolev inequalities, convex-hull property, and classical tangent are proved. Several representation and curvature-monotonicity items remain. |
| 5. Regularity and harmonic approximation | **2/40 (5.00%)** | 10 | 4 | 24 | Determinant remainder, selected Euler–Lagrange identities, and scalar/arbitrary-codimension model estimates exist, but the general replacement, tilt-decay, main regularity, conical approximation, and applications remain. |
| 6. Currents | **24/95 (25.26%)** | 7 | 8 | 56 | Genuine `C∞` test forms, LF continuous-dual equivalence, boundary transpose, mass/support definitions, affine pushforward, and fixed-support parameter slices are present. General products, slicing, deformation, flat topology, and rectifiability/compactness remain. |
| 7. Area-minimizing currents | **0/50 (0%)** | 17 | 0 | 33 | No source row yet counts as a completed proof or definition. Existing Lean scaffolding does not complete a source item. Existence, compactness, tangent cones, and regularity remain. |
| 8. General varifolds and rectifiability | **15/43 (34.88%)** | 9 | 8 | 11 | Corrected constancy, tangent tests, Piola/weak-derivative machinery, gluing, measure representation, actual blow-ups, and model scaling corrections are developed. General tangent compactness and cone homogeneity remain. |
| Appendix A. General regularity theorem | **3/6 (50.00%)** | 1 | 0 | 2 | Three interface/definition items are complete; the principal regularity proof is not complete. |
| Appendix B. Stable minimal cones | **0/16 (0%)** | 5 | 2 | 9 | The B.10/B.11 coordinate calculations are real Lean proofs but remain ledger-`partial` because the geometric adapter from actual cones to those hypotheses is still missing. |

### Current live Simon work not yet counted above

The active Chapter 2 Whitney route has compiled intermediate modules for:

- the exact compact-uniform Whitney jet condition and nearest-anchor affine
  first-order matching on the closed set;
- an actual Whitney/Vitali ball cover of the complement, with uniform finite
  overlap and local finiteness of enlarged closed balls;
- rescaled smooth bumps with a first-derivative bound, a positive finite bump
  sum, and normalized weights smooth on the complement.

The quantitative derivative sum, affine patching, continuity of the derivative
across the closed set, the full Whitney `C¹` extension theorem (Simon 1.6), and
then the `C¹` approximation theorem (Simon 1.5) are still open. These files are
therefore not included in the completed ledger ratios.

## 2. `master207A.tex`

### Per-topic-chapter statement coverage

| Ch. | Topic | Completed statement environments | Status |
|---:|---|---:|---|
| 1 | Target theorem, conventions and chapter guide | n/a: 0 counted environments | Framework prose; zero denominator is not a completion claim. |
| 2 | Inherited foundation and PC reuse boundary | n/a: 0 counted environments | Reuse policy and release gates remain separate obligations. |
| 3 | Metric geometry and pointed limits | **31/32 (96.88%)** | Almost complete. MC18 is the sole remaining statement environment; it depends on Chapter 4 through AC41. Named contracts: **21/24**. |
| 4 | Alexandrov geometry and local models | **38/107 (35.51%)** | AC01–AC37 are complete. AC38 is next. Named contracts: **37/105**. |
| 5 | Three-manifold topology, prime factors and torus cuts | n/a: 0 counted environments | Prose/interface chapter; no faithful completion credit yet. |
| 6 | Seifert fibrations and graph manifolds | **0/6 (0%)** | Not yet started in faithful source order. |
| 7 | Thurston geometries and model realization | **0/10 (0%)** | Not yet started in faithful source order. |
| 8 | Hyperbolic geometry, cusps and thick limits | **0/158 (0%)** | Not yet started in faithful source order. |
| 9 | Ricci-flow PDE interfaces and surviving gaps | n/a: 0 counted environments | Interface prose; no faithful completion credit yet. |
| 10 | Perelman estimates and geometric compactness | n/a: 0 counted environments | Interface prose; no faithful completion credit yet. |
| 11 | Ricci flow with surgery | n/a: 0 counted environments | Interface prose; no faithful completion credit yet. |
| 12 | Long-time behavior and thick/thin decomposition | **0/9 (0%)** | Not yet started in faithful source order. |
| 13 | Local collapsing theory | **0/171 (0%)** | Not yet started in faithful source order. |

Whole-file progress is now **69/493 = 14.00%**. Chapters 3 and 4 together
are **69/139 = 49.64%** by statement environments and **58/129 = 44.96%** by
named contracts.

### Newly completed AC37

AC37 is now kernel-checked and assembled. It proves, for the already extracted
proper pointed subsequential limit:

- source local comparison is available eventually on every fixed ball;
- compact-buffer separability and the intrinsic homeomorphism convert the
  source local Hausdorff bound into the finite global bound required by AC36;
- recursively increasing source indices retain all eventual predicates;
- actual AC34 lifts have convergent finite distance configurations;
- AC35 passes the three variable-curvature comparison angles to curvature
  zero, giving the global four-point inequality;
- MC14 supplies the length-space and geodesic properties;
- direct Euclidean cosine-law algebra gives the printed squared-distance
  inequality along every proportional geodesic, including endpoint and
  collision cases.

The assembled theorem is `extracted_limit_nonnegative_comparison`.

## 3. `master207B.tex`

The older `Poincare/Master207B.lean` is an executable conditional schema, not a
proof of the general TeX statements, and is excluded from faithful coverage.

| Ch. | Topic | Completed statement environments | Status |
|---:|---|---:|---|
| 14 | Compatible fibrations and collapse assembly | **0/142 (0%)** | Not yet started in faithful source order. |
| 15 | Ambient transport and reconstruction | **0/22 (0%)** | Not yet started in faithful source order. |
| 16 | Global assembly and Geometrization | **0/21 (0%)** | Not yet started in faithful source order. |

The five appendix chapters—implementation crosswalk, proof readiness, M2A
evidence, source records, and development gates—contain no counted mathematical
statement environments. They remain audit and implementation obligations, not
mathematical completion credit.

Whole-file faithful coverage is **0/185 = 0%**. Across both TeX files it is
**69/678 = 10.18%**.

## 4. Verification at this snapshot

- Full source build: **3,593/3,593 jobs passed**.
- Geometrization aggregate plus checked-in axiom audit:
  **2,835/2,835 jobs passed**.
- The AC37 development adds four modules and **712 lines**.
- The checked AC37 declarations depend only on `propext`,
  `Classical.choice`, and `Quot.sound`.
- Static scans of the AC37 files found no `sorry`, `admit`, project-local
  `axiom`, or `unsafe` proof shortcut.
- No web search or `rust.cat` endpoint was used.

## 5. Immediate next work

1. Chapter 4 AC38: transfer internal finite nets to a limit ball.
2. AC39–AC40: quantitative covering and Hausdorff-dimension closure.
3. AC41: assemble the growing-region compactness bridge.
4. Use AC41 to close Chapter 3's final statement MC18.
5. In parallel, finish Simon Chapter 2's Whitney `C¹` extension and
   approximation route.

The global objective remains the full formalization of the Simon book and both
GC TeX files. This report does not claim that objective is complete.
