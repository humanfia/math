# Formalization progress report: latest 30 hours

**Reporting window:** 2026-10-01 20:30:51 UTC through 2026-10-03 02:30:51 UTC  
**Lean toolchain:** `4.35.0-rc3`  
**Repository snapshot:** `94722581eb431163770132061c0dc4622d42e81b`

This report separates the three source corpora.  Lean line counts and successful
compilation are throughput and integrity evidence; they are not treated as
proof of source completion.

## 1. Overall repository progress

- 73 commits in the reporting window.
- 63,681 lines added and 262 lines deleted.
- 289 unique paths changed.
- The pushed `wiki/` tree contains 286 Lean files and 63,401 lines of Lean.
- The source project completed `lake build`: 3,589 jobs passed.
- The pushed branch was clean and synchronized with `origin/main` at the
  snapshot commit above.

The completed declarations were checked for `sorry`, `admit`, project-local
`axiom`, and `unsafe` proof shortcuts.  The audited theorem closure contains
only the standard dependencies `propext`, `Classical.choice`, and `Quot.sound`.
No `rust.cat` endpoint or web search was used.

## 2. Simon GMT book result

The full-book reconciliation ledger has 496 source items:

| Classification | Items |
|---|---:|
| proved | 131 |
| defined | 52 |
| covered by Mathlib | 2 |
| source erratum resolved | 12 |
| cross-reference | 59 |
| expository | 6 |
| partial | 28 |
| unreviewed | 206 |
| **Total** | **496** |

Consequently:

- 262/496 = **52.82%** have a final ledger classification.
- 197/496 = **39.72%** are backed by a proof, faithful definition, Mathlib
  theorem, or proved source correction.
- 234/496 = **47.18%** remain mathematically unfinished: 28 partial and 206
  unreviewed.

During the reporting window the Simon path received 17 commits, with 43,408
additions and 234 deletions.  The pushed `Poincare/SimonGMT/` subtree contains
206 Lean files and 42,385 lines.

The latest ledger improvement resolves `SIMON-C01-3.25`.  The PDF incorrectly
refers to nonexistent clause `3.23(iii)`; Lean proves the intended Euclidean
specialization of `3.24(iii)` and defines the singular part and its evaluation
formula.  The row therefore moved from `partial` to a completed
`source-erratum`.

The next book work is not counted as complete yet.  Simon 1.5, the C1
approximation theorem, depends on Simon 1.6, the Whitney C1 extension theorem.
Mathlib has no compatible closed-jet extension theorem strong enough for this
use, so the actual Whitney-jet construction is being formalized rather than
replacing the theorem by an assumed schema.

## 3. `master207A.tex` result

The whole-file statement-environment census is:

| Environment | Count |
|---|---:|
| definition | 28 |
| lemma | 272 |
| proposition | 64 |
| theorem | 99 |
| corollary | 30 |
| **Total** | **493** |

The faithful source-ordered development has completed **68/493 = 13.79%** of
these statement environments.

| Source range | Statement coverage | Named-contract coverage |
|---|---:|---:|
| Chapter 3 | 31/32 = **96.88%** | 21/24 = **87.50%** |
| Chapter 4 | 37/107 = **34.58%** | 36/105 = **34.29%** |
| Chapters 3 and 4 combined | 68/139 = **48.92%** | 57/129 = **44.19%** |

The denominator is the literal count of TeX `definition`, `lemma`,
`proposition`, `theorem`, and `corollary` environments.  It is not a page count
or a Lean-line count.  Substantive remarks and displayed prose require a
separate source audit and can add obligations; they do not silently reduce the
denominator.

### Latest completed theorem: AC36

AC36 is implemented in two new modules totaling 533 lines.  It proves:

- ambient minimizing paths have length below `2R` and remain in the strict
  ball `B(o,2R)`;
- intrinsic and ambient distances agree throughout the required region;
- every relevant subtriangle side is below `4R < D = 5R`;
- every required intrinsic closed `2D = 10R` ball is complete, using the
  strict ambient margin `12R < 16R`;
- local four-point comparison and radial angle monotonicity yield the ambient
  four-point inequality on `B(o,R)`, including all collision cases.

The proof assumes neither global properness of the source nor completeness of
the open intrinsic region.  Its local Toponogov boundary remains explicit, as
required by the source.  AC01 through AC36 are complete.  AC37 is active and is
not included in the completed ratios.

The AC36 result was committed and pushed as:

```text
94722581eb431163770132061c0dc4622d42e81b
formalize buffered four-point comparison
```

## 4. `master207B.tex` result

The whole-file statement-environment census is:

| Environment | Count |
|---|---:|
| definition | 9 |
| lemma | 103 |
| proposition | 31 |
| theorem | 35 |
| corollary | 7 |
| **Total** | **185** |

Faithful source-ordered coverage is currently **0/185 = 0%**.  The older
`Master207B.lean` file is a finite/conditional executable schema; it does not
prove the general TeX statements and is deliberately excluded from completion
credit.

Across both TeX files, faithful statement-environment coverage is therefore
**68/678 = 10.03%**.

## 5. Verification and repository integrity

- Full source build: **3,589/3,589 jobs passed**.
- AC36 aggregate build and the checked-in declaration audit passed.
- No newly completed file contains `sorry`, `admit`, a project-local `axiom`,
  or `unsafe` proof code.
- The destination repository was not recompiled, following the instruction to
  include already checked files without checking them again there.
- Protected legacy file hashes remained unchanged:

```text
635afe0dc7f409c6ebefac63b5fdb535e2a30dbd1e3c82ed825ed848035826c2  wiki/Poincare/Master207A.lean
cf1d5f91703d0a82f5fe5a0c4fe4812cd056d3b23fcc6b230c22bef1b483f30e  wiki/Poincare/Master207B.lean
```

## 6. Current active work

- **GC AC37:** transfer the variable-curvature source four-point inequalities
  through actual pointed approximations to the global curvature-zero
  four-point inequality on the limit, followed by the squared-distance
  inequality along proportional geodesics.
- **Simon 1.6 -> 1.5:** implement the genuine Whitney C1 extension foundation,
  then use it to finish the C1 approximation theorem.

The full formalization objective remains active.  This report does not claim
completion of the book or either complete TeX file.
