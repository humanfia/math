# `clifford-gaussian-return` — Nonplanar $O(2)\times O(2)$ Gaussian Self-Shrinking Disk in $\mathbb{R}^5$ & All-Dimension Return to Minimal Hyperspheres in $S^{k+4}$

- **Target Theorem** ([`Challenge.lean`](./Challenge.lean), [`ChallengeDeps.lean`](./ChallengeDeps.lean), [`Solution.lean`](./Solution.lean)): **`clifford_gaussian_return`**
- **Toolchain**: **Lean 4** (`leanprover/lean4:v4.36.0`) + **Mathlib** (`fc4f59e5`)
- **Verification Status**: **Completed & Dual-Kernel `ACCEPTED`** — verified independently by both the **Lean 4** kernel (`leanchecker` + `comparator-t` parallel replay) and the external Rust proof checker **`nanoda`** (`lean4export` + `nanoda-t`)
- **Axiom Footprint** ([`metadata/axioms.txt`](./metadata/axioms.txt)): `[propext, Classical.choice, Quot.sound]` (**`0` `sorry`**, **`0` custom axioms**, **`0` `native_decide` / `unsafe` / `@[extern]`**)
- **Pruned Closure Commit**: `b3ee30da9fa6f5b1e3454238c2b3e85022132294` (Primary Route `s001`: `o001`–`o005` -> `Submission/Obl/Root.lean`)

---

## 1. Mathematical Statement & Geometric Significance

In Euclidean space $X = \mathbb{R}^5 = \mathbb{R}^2_u \oplus \mathbb{R}^2_v \oplus \mathbb{R}_t$ with the centered Gaussian weight $(2\pi)^{-2} e^{-|x|^2/2}$, independent $O(2) \times O(2)$ rotations on the first two coordinate planes, and orientation-reversing block-swap reflection $s(u, v, t) = (v, u, -t)$, **`clifford_gaussian_return`** resolves two coupled problems in geometric analysis simultaneously:

1. **Counterexample to Higher-Dimensional Plane Rigidity for Properly Embedded Self-Shrinkers (`disk f`)**:
   - Constructs a smooth defining function $f \in C^\infty(\mathbb{R}^5)$ whose zero set $\Sigma = f^{-1}(0) \subset \mathbb{R}^5$ is a **nonplanar**, properly embedded, $O(2)\times O(2)$-invariant, swap-odd self-shrinking hypersurface ($\operatorname{div}_\Sigma \nu_\Sigma = \langle x, \nu_\Sigma\rangle$) diffeomorphic to $\mathbb{R}^4$, equipped with a smooth $r^{-2}$ conical collar at infinity (`collar f`) over a regular spherical link $L_\infty \subset S^4$ and finite Gaussian area (`gaussianArea f < ⊤`).
   - Whereas Brendle's genus-zero classification (2016) forces every properly embedded topological-$\mathbb{R}^2$ self-shrinker in $\mathbb{R}^3$ to be a flat plane and Kleene–Møller (2014) force every $O(n)$-rotational topological-$\mathbb{R}^n$ shrinker in $\mathbb{R}^{n+1}$ to be a hyperplane, $\Sigma \cong \mathbb{R}^4 \subset \mathbb{R}^5$ demonstrates that topological-plane rigidity fails in $\mathbb{R}^5$ under rank-two $O(2)\times O(2)$ symmetry.

2. **Unconditional All-Parity Return to Non-Equatorial Minimal Hyperspheres $S^{k+3} \subset S^{k+4}$ (`cone k (B k)`)**:
   - Establishes an integer threshold $k_0 \ge 2$ such that for **every** integer $k \ge k_0$ (**both even and odd parities**, with no subsequence extraction or metric perturbation), there exists a smooth $1$-homogeneous $O(2)\times O(2)\times O(k)$-invariant swap-odd minimal cone $B_k^{-1}(0) \subset \mathbb{R}^5_X \oplus \mathbb{R}^k_Z$ — smooth and regular **across the collapsed $O(k)$ singular stratum $\{Z = 0\}$** — whose unit-sphere link $M_k = B_k^{-1}(0) \cap S^{k+4}$ is a smooth embedded **non-equatorial** minimal hypersurface diffeomorphic to the standard sphere $S^{k+3}$.
   - In the equatorial concentration chart $\operatorname{chart}_k(x) = \bigl(x, (\sqrt{k-1}, 0, \dots, 0)\bigr)$, the chart slices $g_k \in C^\infty(\mathbb{R}^5)$ agree in zero set and sign with $B_k \circ \operatorname{chart}_k$, converge to $f$ in $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$, and satisfy global normalized Hausdorff area convergence without collar or neck loss:
     $$\lim_{k \to \infty} \frac{\mathcal{H}^{k+3}\bigl(B_k^{-1}(0) \cap S^{k+4}\bigr)}{\mathcal{H}^{k+3}(S^{k+3})} = \frac{\int_{f^{-1}(0)} e^{-|x|^2/2}\,d\mathcal{H}^4}{\int_{\mathbb{R}^4} e^{-|y|^2/2}\,d\mathcal{H}^4} < \infty.$$

---

## 2. Expositions & Proof Architecture

The mathematical expositions and supporting documents are in this project directory:

- **[`Clifford_Gaussian_Return.pdf`](./Clifford_Gaussian_Return.pdf)** ([`Clifford_Gaussian_Return.tex`](./Clifford_Gaussian_Return.tex)) — **English Mathematical Paper (`amsart`)**: Standalone journal-style mathematical proof of Theorem 1.1 (`clifford_gaussian_return`), aligned section-by-section with the Lean 4 formalization (*A Nonplanar $O(2)\times O(2)$-Equivariant Self-Shrinking Disk in $\mathbb{R}^5$ and Its All-Dimension Return to Minimal Hyperspheres in $S^{k+4}$*).
- **[`Clifford_Gaussian_Return_ZH.pdf`](./Clifford_Gaussian_Return_ZH.pdf)** ([`Clifford_Gaussian_Return_ZH.tex`](./Clifford_Gaussian_Return_ZH.tex)) — **中文完整数学论文与核验证报告 (`xeCJK`)**: 面向微分几何与几何分析研究者的完整自包含中文数学证明与模块对照报告（*$\mathbb{R}^5$ 中非平面 $O(2)\times O(2)$-等变自收缩圆盘及其向全体高维极小超球面 $S^{k+3}\subset S^{k+4}$ 的高斯回归*）。
- **[`PROOF_COMPLETENESS_AUDIT.md`](./PROOF_COMPLETENESS_AUDIT.md)** & **[`REMAINING_OBLIGATIONS.md`](./REMAINING_OBLIGATIONS.md)** — Detailed statement-fidelity audit, top-to-bottom deductive chain trace (`s001`: `o001`–`o005`), and full decomposition-tree census across primary and backup routes.
- **[`PROBLEM.md`](./PROBLEM.md)**, **[`BOARD.md`](./BOARD.md)**, **[`LIBRARY.md`](./LIBRARY.md)** — Original problem specification, obligation board, and proved theorem catalog.

### Five-Pillar Deductive Structure (`Submission/Obl/Root.lean`, Primary Route `s001`)

All components reduce through $(1,2)$-homogeneous profiles $H(t x, t^2 s) = t H(x, s)$ on $\mathbb{R}^5 \times [0, \infty)$ with continuous inverse-dimension parameter $l_k = (k - 1)^{-1} \downarrow 0$ (`Submission/Lib/CliffordProfile.lean`):

| Pillar ID | Module (`Submission/Obl/...`) | Mathematical Role |
| :--- | :--- | :--- |
| **`o001`** | [`Clifford__gaussianProfile.lean`](./Submission/Obl/Clifford__gaussianProfile.lean) | Existence, admissibility, radial transversality, and linearized Jacobi nondegeneracy of the $l = 0$ Gaussian shrinking disk profile $H$ (`Solves 0 H`) via $114 \times 301$ dyadic Chebyshev trial Barrier + 3-zone Jacobi coercivity + polynomial compactness (`o007`, `o008`, `o010`, `o044`, `o045`, `o167`). |
| **`o002`** | [`Clifford__continueProfile.lean`](./Submission/Obl/Clifford__continueProfile.lean) | Uniform degenerate-elliptic higher-jet Bernstein bounds across the Fichera–Keldysh boundary $s = 0$ (`o019`, `o020`) and implicit-function continuation to minimal cone profiles $P_k$ (`Solves l_k P_k`) for all $k \ge k_0$ (`o021`). |
| **`o003`** | [`Clifford__radialParametrizations.lean`](./Submission/Obl/Clifford__radialParametrizations.lean) | Norm-preserving global diffeomorphic radial parametrizations $F : \mathbb{R}^4 \xrightarrow{\sim} f^{-1}(0)$ and $F_k : \mathbb{R}^{k+4} \xrightarrow{\sim} B_k^{-1}(0)$ together with compact chart convergence. |
| **`o004`** | [`Clifford__areaFormulas.lean`](./Submission/Obl/Clifford__areaFormulas.lean) | Exact identification of Mathlib Hausdorff ratios `gaussianArea (slice H)` and `sphereArea k (coneFn k P_k)` with profile radial Jacobian integrals `diskMean` and `linkMean`. |
| **`o005`** | [`Clifford__coneMoment.lean`](./Submission/Obl/Clifford__coneMoment.lean) | Intrinsic tangential-divergence identity on minimal cones (`o011`–`o014`) yielding the uniform exterior second-moment bound $\operatorname{moment}_k(A_k) \le \frac{5}{k+4}\operatorname{linkMean}_k(A_k)$ that rules out mass loss near $Z = 0$. |

---

## 3. Codebase Metrics & Dual-Kernel Verification

This directory contains the **strictly pruned transitive closure** of `Solution.lean` -> `Submission.lean` -> `Submission/Obl/Root.lean` (`0` unimported backup stubs):

| Component | `.lean` Files | Lines of Code |
| :--- | ---: | ---: |
| Frozen Problem Specification (`Challenge.lean`, `ChallengeDeps.lean`, `Solution.lean`, `WorkspaceTest.lean`) | `4` | `523` |
| Entry & Helpers (`Submission.lean`, `Submission/Helpers.lean`) | `2` | `10` |
| Shared Verified Library (`Submission/Lib/**`) | `303` | `59,666` |
| Proved Obligations (`Submission/Obl/Root.lean` + `727` transitive `Submission/Obl/**` modules) | `728` | `130,508` |
| **Deliverable Closure (`Solution.lean` + `Submission.lean` + `Submission/**`)** | **`1,034`** | **`190,201`** |
| **Total `.lean` Files in Package** | **`1,037`** | **`190,707`** |

The proof exported by `Solution.lean` contains no `sorry`. The only placeholder is in the frozen benchmark statement `Challenge.lean`, which the proof does not import.

### Reproducing Verification Locally

The [Lake manifest](./lake-manifest.json) pins Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [archived verification report](./metadata/REPORT.md) records a different full hash with the same `fc4f59e5` prefix. The results below describe that archived run.

1. **Standard Lean 4 Build & Kernel Replay (`v4.36.0`)**:
   ```bash
   lake build Challenge Solution
   lake env leanchecker Solution
   ```
   - `lake build Challenge Solution`: `exit=0` across all `1,036` modules; `#print axioms clifford_gaussian_return` yields strictly `[propext, Classical.choice, Quot.sound]`.
   - `lake env leanchecker Solution`: `exit=0` in `355.17s` across `12,166` loaded modules (`93,450` reachable constants).
2. **Independent `nanoda` Dual-Kernel Replay (`lean4export` + `nanoda_bin 0.4.17`)**:
   - `lean4export Solution`: exports `1,191,481,179` bytes (`1.19 GB`, `21,545,211` lines) in `181.16s` (`exit=0`).
   - `nanoda` (16 threads, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`): **`Checked 94651 declarations with no errors`** in `242.61s` (`exit=0`).
   - Full normalized verification artifacts are recorded in [`metadata/result.json`](./metadata/result.json), [`metadata/axioms.txt`](./metadata/axioms.txt), [`metadata/REPORT.md`](./metadata/REPORT.md), and [`metadata/check.log`](./metadata/check.log).
