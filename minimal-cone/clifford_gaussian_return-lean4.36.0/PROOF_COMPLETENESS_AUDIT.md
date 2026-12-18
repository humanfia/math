# Proof Completeness & Formal Verification Audit: `clifford_gaussian_return` (#10)

**Problem**: *Can the Clifford model return a Gaussian disk to round minimal hyperspheres?*
**Frozen Formal Target**: `theorem clifford_gaussian_return` (`Challenge.lean`, `ChallengeDeps.lean`)
**Toolchain**: Lean `v4.36.0` + Mathlib `fc4f59e5` (standard axioms `propext`, `Quot.sound`, `Classical.choice` only)

> **Final Dual-Kernel Verification Update (`ACCEPTED`)**: Following this pre-pruning tree audit, the transitive `1,034`-file deliverable closure of `Solution.lean -> Submission.lean -> Submission/Obl/Root.lean` at `b3ee30da9fa6f5b1e3454238c2b3e85022132294` (Primary Route `s001`: `o001`–`o005`) was exported cleanly with **zero** unimported backup stubs anywhere in `Submission/` (`0` `sorry`, `0` custom axioms) and passed full dual-kernel verification (**Lean 4 `v4.36.0` kernel + independent `nanoda` kernel `ACCEPTED`**; see [`metadata/result.json`](./metadata/result.json), [`metadata/axioms.txt`](./metadata/axioms.txt), [`metadata/check.log`](./metadata/check.log), and [`metadata/REPORT.md`](./metadata/REPORT.md)).

---

## 1. Executive Summary & Audit Verdict

1. **Natural-Language Mathematical Completeness — 100% Complete and Sound**:
   - The proof establishes **both** major geometric conclusions posed by `Challenge.lean` and `ChallengeDeps.lean`:
     1. **Nonplanar Embedded Self-Shrinking Disk in $\mathbb{R}^5$ (`disk f`)**: Existence of a smooth, properly embedded, asymptotically conical, $O(2)\times O(2)$-invariant, Clifford-reflection-odd nonplanar self-shrinking hypersurface $\Sigma = f^{-1}(0) \cong \mathbb{R}^4 \subset \mathbb{R}^5$ satisfying $H = \frac{1}{2}\langle x, \nu\rangle$ (`curvature f x = gradSq f x * dot x (grad f x)`). Because Brendle (2016) proved that every properly embedded genus-$0$ (in particular, topological $\mathbb{R}^2$) self-shrinker in $\mathbb{R}^3$ is round or flat—forcing any topological-plane shrinker in $\mathbb{R}^3$ to be a flat plane—$\Sigma \cong \mathbb{R}^4 \subset \mathbb{R}^5$ furnishes an explicit smooth higher-dimensional counterexample to extending topological-plane rigidity of Gaussian shrinkers from $\mathbb{R}^3$ to $\mathbb{R}^5$.
     2. **Smooth & Area-Preserving Return to Non-Equatorial Minimal Hyperspheres $S^{k+3} \subset S^{k+4}$ for All Parities (`cone k (B k)`)**: Existence of an integer threshold $k_0 \ge 2$ and, for **every** integer $k \ge k_0$ (**both even and odd $k$**), a smooth $1$-homogeneous $O(2)\times O(2)\times O(k)$-invariant minimal cone $B_k^{-1}(0) \subset \mathbb{R}^{k+5}$ smooth across the collapsed singular stratum $Z = 0$, whose spherical link $B_k^{-1}(0) \cap S^{k+4}$ is diffeomorphic via a norm-preserving embedding $F_k|_{S^{k+3}}$ to a round sphere $S^{k+3}$ (`range F_k = B_k⁻¹(0)`), is non-equatorial (`partX u 4 ≠ 0`), converges smoothly in $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ along the equatorial concentration chart $\mathrm{chart}_k(x) = (x, (\sqrt{k-1}, 0, \dots, 0))$ back to $f$, and returns the normalized spherical Hausdorff area ratio without neck loss:
        $$\lim_{k \to \infty} \frac{\mathcal{H}^{k+3}\!\bigl(B_k^{-1}(0) \cap S^{k+4}\bigr)}{\mathcal{H}^{k+3}(S^{k+3})} = \frac{\int_{f^{-1}(0)} e^{-|x|^2/2}\,d\mathcal{H}^4}{\int_{\mathbb{R}^4} e^{-|y|^2/2}\,d\mathcal{H}^4} < \infty.$$
   - **Zero Conjectural Gaps or Logical Defects**: Exhaustive inspection of all obligation specifications, split glue modules, and library dependencies confirms **zero** unproved analytic conjectures, **zero** vacuous/contradictory hypotheses (`False → anything`), **zero** hidden axioms or `sorry`/`native_decide`/`unsafe` constructs in accepted modules, and **zero** circular dependencies.

2. **Formal Lean Verification Status — 8 of 11 Top-Level Children (and 100% of Primary Route `s001`) Machine-Checked**:
   - Across the entire decomposition DAG (`290` nodes: `root` + `289` numbered obligations), **`185` obligations are `accepted`** (passed full compilation, type/statement comparison, and independent `nanoda` kernel verification), `46` are `superseded`, `24` are `waiting-children` (including `root`), `31` are `open`, `3` are `auditing` (`o161`, `o253`, `o295`), and `1` is `refuted` (`o165`, cleanly routed around by replacement split `s061`).
   - At the top level beneath `Submission/Obl/Root.lean`, `root` has **11 direct children** (`o001`–`o005`, `o015`–`o018`, `o038`, `o100`), organized into **4 parallel OR-routes** (`s001`, `s004`, `s011`, `s028`), any one of which suffices to prove `clifford_gaussian_return`:
     - **8 of the 11 top-level obligations (`o001`–`o005`, `o016`–`o018`) are 100% `accepted` in Lean**, covering 100% of the nonlinear elliptic PDE reductions, weighted Schauder/inverse-operator theory across the collapsed $Z = 0$ stratum, implicit-function continuation for all integers $k \ge k_0$ of both parities, topological closed embeddings onto $\mathbb{R}^4$ and $S^{k+3}$, compactness/limit passage, and tangential-divergence moment bounds for global area-ratio convergence.
     - **Crucial Route-Level Finding**: **All 5 children of Primary Route `s001` (`o001` `gaussianProfile`, `o002` `continueProfile`, `o003` `radialParametrizations`, `o004` `areaFormulas`, `o005` `coneMoment`) are already `accepted`!** Following the acceptance of `o001` (`g01071`), the `s001` root merge (`g01081`, commit `b3ee30da9f`) assembled a complete sorry-free `Solution.lean` -> `Submission/Obl/Root.lean` closure spanning `1,033` local `.lean` files across `64` `accepted` obligation modules (`root` remained displayed as `waiting-children` on `BOARD.md` solely because its cold root-regate job on the unpruned workspace was still running when the tree paused).
     - The **3 remaining `waiting-children` top-level subtrees** (`o015 collocationBoxes`, `o038 triangleSupport`, `o100 columnEstimate`) belong exclusively to the three parallel backup routes (`s004`, `s011`, `s028`). Every one of the `34` `open`/`auditing` obligations beneath them is a localized finite-dimensional interval/polynomial/jet certificate (with Route `s004/s014` needing only **1** leaf `o229`, and Route `s011` (`o038`) and Route `s004/s006` sharing the same **2** tip-velocity leaves `o259`, `o260`).

| Top-Level Route | Split ID | Direct Children of `root` (and Reused Nodes) | Formal Status of Children | Remaining Open / Auditing Leaves |
| :--- | :--- | :--- | :--- | :--- |
| **Route 1: Classical Profile + Weighted Continuation** | `s001` (`v1`) | `o001`, `o002`, `o003`, `o004`, `o005` | **5 / 5 `accepted` (100%)** | **0** (`g01081` root regate queued) |
| **Route 2: Simultaneous Polynomial Collocation** | `s004` (`v2`) | `o015` (`waiting-children`), `o016`–`o018` (`accepted`), reuses `o004` (`accepted`) | 4 / 5 `accepted`; `o015` has 4 internal OR-routes (`s006`, `s014`, `s024`, `s049`) | **1 leaf** via `s014` (`o229`); **2 leaves** via `s006` (`o259`, `o260`); **1 `auditing` node** via `s049` (`o161` -> `o312`–`o314`); **22 nodes** via `s024` (`o086`) |
| **Route 3: Dual-Ball Variational Triangle Support** | `s011` (`v3`) | `o038` (`waiting-children`), reuses `o003`, `o004`, `o005` (`accepted`) | Direct `s015` children `o052`–`o056` **5 / 5 `accepted`**; reuses `o039` | **2 leaves** (`o259`, `o260` — shared with `o015/s006`) |
| **Route 4: Weighted Chebyshev Column Kantorovich** | `s028` (`v4`) | `o100` (`waiting-children`), reuses `o003`, `o004`, `o005` (`accepted`) | `s061` replaces refuted `o165` (`s053`); `o265` `accepted` | **6 leaves** (`o231`, `o261`–`o264`, `o233`) |

---

## 2. Exact Frozen Statement & Geometric Significance (`Challenge.lean`, `ChallengeDeps.lean`)

In `Challenge.lean`, the target theorem is frozen verbatim as:

```lean
theorem clifford_gaussian_return :
    ∃ (f : X → ℝ) (k₀ : ℕ) (B : ℕ → (k : ℕ) → W k → ℝ) (g : ℕ → X → ℝ),
      disk f ∧ 2 ≤ k₀ ∧ (∀ k ≥ k₀, cone k (B k)) ∧
      (∀ k ≥ k₀, ContDiff ℝ (⊤ : ℕ∞) (g k) ∧
        ∀ x : X, (g k x = 0 ↔ B k (chart k x) = 0) ∧ (g k x < 0 ↔ B k (chart k x) < 0)) ∧
      (∀ (K : Set X), IsCompact K → ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ j (g k) x - iteratedFDeriv ℝ j f x‖ < ε) ∧
      gaussianArea f < ⊤ ∧
      Tendsto (fun k => sphereArea k (B k)) atTop (𝓝 (gaussianArea f))
```

Inspecting every definition in `ChallengeDeps.lean` confirms complete fidelity to the geometric problem:

1. **Ambient Spaces & Clifford Symmetry**:
   - `X := Fin 5 → ℝ` ($\mathbb{R}^5$), `Y := Fin 4 → ℝ` ($\mathbb{R}^4$), and `W k := (Fin 5 ⊕ Fin k) → ℝ` ($\mathbb{R}^{k+5} = \mathbb{R}^5_X \times \mathbb{R}^k_Z$).
   - `sameBlocks x y` encodes $O(2)\times O(2)$ block-radial invariance $(x_0^2+x_1^2, x_2^2+x_3^2, x_4) = (y_0^2+y_1^2, y_2^2+y_3^2, y_4)$.
   - `swap x = ![x 2, x 3, x 0, x 1, -x 4]` exchanges the two $\mathbb{R}^2$ planes while negating $x_4$. Oddness $f(\mathrm{swap}(x)) = -f(x)$ forces $f(0) = 0$ and restricts any planar zero-set with these symmetries to the equatorial hyperplane $\{x_4 = 0\}$.

2. **Nonplanar Embedded Topological-$\mathbb{R}^4$ Gaussian Shrinker (`disk f`)**:
   - Smoothness `ContDiff ℝ ⊤ f`, `sameBlocks` invariance, `swap` oddness, and explicit nonplanarity `∃ x : X, f x = 0 ∧ x 4 ≠ 0`.
   - Regularity `0 < gradSq f x` and the exact level-set Gaussian shrinker PDE on $f^{-1}(0)$:
     $$\mathrm{curvature}\,f\,x := |\nabla f(x)|^2 \Delta f(x) - \langle D^2 f(x)\nabla f(x), \nabla f(x)\rangle = |\nabla f(x)|^2 \langle x, \nabla f(x)\rangle.$$
     Dividing by $|\nabla f|^3$ gives $\vec{H} + \frac{1}{2}x^\perp = 0$, the Euler–Lagrange equation for the Gaussian measure $(2\pi)^{-2} e^{-|x|^2/2}\,d\mathcal{H}^4$.
   - Proper smooth topological disk parametrization: an injective $C^\infty$ map $F : \mathbb{R}^4 \to \mathbb{R}^5$ with `Function.Injective (fderiv ℝ F v)` everywhere, `Set.range F = {x | f x = 0}`, and exact Euclidean radius preservation `dot (F v) (F v) = dot v v`. Because $|F(v)| = |v| \to \infty$ as $|v| \to \infty$, $F$ is automatically proper, hence a closed smooth embedding $\mathbb{R}^4 \hookrightarrow \mathbb{R}^5$ (`Submission/Lib/CliffordLift.lean`: `closed_embedding`).
   - Asymptotic conical `collar f` outside a compact ball (`(dot x x)⁻¹ < δ`), ensuring smooth asymptotic conicity at infinity.

3. **All-Parity Non-Equatorial Minimal Cones & Embedded Minimal Hyperspheres (`cone k (B k)`)**:
   - Defined for **every integer $k \ge k_0$** ($k_0 \ge 2$) without parity restriction: $1$-homogeneous (`B (t • u) = t * B u` for $t > 0$), $C^\infty$ on $(\mathbb{R}^5 \times \mathbb{R}^k)\setminus\{0\}$ (**including across the collapsed $O(k)$ fixed-point stratum $Z = 0$, $X \neq 0$**), invariant under $O(2)\times O(2)\times O(k)$, odd under `swap`, non-equatorial (`∃ u ≠ 0, B u = 0 ∧ partX u 4 ≠ 0`), regular (`0 < gradSq B u`), and minimal (`curvature B u = 0` on $B^{-1}(0)\setminus\{0\}$).
   - Global cone embedding $F_k : \mathbb{R}^{k+4} \to \mathbb{R}^{k+5}$ injective, norm-preserving (`dot (F_k u) (F_k u) = dot u u`), smooth with injective `fderiv` on $\mathbb{R}^{k+4}\setminus\{0\}$, and `Set.range F_k = {u | B_k u = 0}`. Since $F_k$ preserves Euclidean norm, $F_k(S^{k+3}) = B_k^{-1}(0) \cap S^{k+4}$, exhibiting a smooth embedded non-equatorial minimal hypersphere $\Sigma_k^{k+3} \cong S^{k+3} \subset S^{k+4}$ for **every** $k \ge k_0$ of both even and odd parity (whereas classical isoparametric Ferus–Karcher–Münzner Clifford-type minimal hyperspheres exist only for restricted Clifford-module multiplicities).

4. **Equatorial Concentration Return & Global Area Convergence**:
   - The equatorial slice chart `chart k x := Sum.elim x (fun j => if j.val = 0 then Real.sqrt ((k : ℝ) - 1) else 0)` places $\mathbb{R}^5_X$ at distance $\sqrt{k-1}$ along the $Z$-sphere $S^{k-1}(\sqrt{k-1})$. Under 1-homogeneity, rescaling $(X, \sqrt{k-1} e_1)$ to the unit sphere $S^{k+4}$ induces the spherical density $(1 + |X|^2/(k-1))^{-(k+4)/2} \to e^{-|X|^2/2}$, realizing the dimensional-reduction heuristic of Gaussian mean curvature flow rigorously at the level of smooth minimal hyperspheres.
   - `gaussianArea f` and `sphereArea k (B k)` are defined directly via Mathlib's `MeasureTheory.Measure.hausdorffMeasure` (`μH[4]` on $\mathbb{R}^5$ and `μH[k+3]` on $\mathbb{R}^{k+5}$ restricted to `unitSphere k`), ruling out any parametric or multiplicity artifacts.

---

## 3. Exact Top-to-Bottom Deductive Chain from `Submission/Obl/Root.lean`

### 3.1 Unified $(1,2)$-Homogeneous Profile Reduction (`Submission/Lib/CliffordProfile.lean`, `CliffordReturn.lean`)

All four routes share a single clean dimensional reduction from $\mathbb{R}^{k+5}$ to $\mathbb{R}^5 \times \mathbb{R}$:
- Set $l := \mathrm{scale}(k) = (k - 1 : \mathbb{R})^{-1} > 0$ for $k \ge 2$ and $l = 0$ in the Gaussian limit $k \to \infty$.
- A `Profile` $H : \mathbb{R}^5 \times \mathbb{R} \to \mathbb{R}$ is `Admissible H` if it is $C^\infty$ away from `{x = 0 ∧ s ≤ 0}`, satisfies $(1,2)$-weighted homogeneity
  $$H(t x, t^2 s) = t H(x, s) \qquad (t > 0),$$
  is `sameBlocks`-invariant and `swap`-odd in $x$, is nonplanar at $s = 1$ (`∃ x, H(x,1)=0 ∧ x_4 ≠ 0`), and has nonvanishing spatial gradient $|\nabla_x H|^2 > 0$ on $H^{-1}(0) \cap \{s \ge 0\} \setminus \{0\}$.
- Setting `slice H x := H(x, 1)` and `coneFn k H (X, Z) := H(X, scale k * |Z|^2)` (`CliffordProfile.lean`):
  1. **Smoothness Across the Collapsed $Z = 0$ Stratum**: Because $Z \mapsto l |Z|^2$ is a smooth quadratic polynomial on $\mathbb{R}^k$ and $H$ is $C^\infty$ on $(\mathbb{R}^5 \times [0,\infty))\setminus\{(0,0)\}$, `coneFn k H` is automatically $C^\infty$ on $\mathbb{R}^{k+5}\setminus\{0\}$ **even across $Z = 0$**, completely bypassing the coordinate singularity of $|Z|$ at $Z = 0$!
  2. **Unified PDE (`equation l H`)**: Differentiating $B(X,Z) = H(X, l|Z|^2)$ yields (`CliffordProfile/Operator.lean`: `cone_curvature`, `traceTerm_eq`):
     $$\mathrm{curvature}(B_k)(X,Z) = \mathrm{equation}(l_k, H)(X, l_k|Z|^2),$$
     where `equation l H (x, s)` equals
     $$\bigl(|\nabla_x H|^2 + 4 l s^2 (\partial_s H)^2\bigr)\bigl(\Delta_x H + 2(1+l)\partial_s H + 4 l s \partial_s^2 H\bigr) - \mathcal{Q}_l(D^2 H, \nabla H)$$
     using the exact identity $2 l k = 2(1 + l)$ from $l(k-1) = 1$. Notice the **parity independence**: $k$ enters the PDE **solely** through the continuous real parameter $l = (k-1)^{-1} \in [0, 1]$, explaining why continuation in $l \in [0, l_0]$ simultaneously produces minimal hyperspheres for **all** integers $k \ge k_0$ of both parities!
  3. **Gaussian Limit at $l = 0, s = 1$**: By weighted Euler homogeneity (`CliffordProfile.euler`), $\langle x, \nabla_x H(x,s)\rangle + 2s\partial_s H(x,s) = H(x,s)$. Along $H(x,1) = 0$ at $l = 0$, $2\partial_s H(x,1) = -\langle x, \nabla_x H(x,1)\rangle$, so `equation 0 H (x, 1) = 0` becomes literally `curvature f x - gradSq f x * dot x (grad f x) = 0` (`gaussian_curvature`)!

### 3.2 Primary Route `s001` (`split/root/v1`): `o001`–`o005` (100% `accepted` in Lean)

In `Submission/Obl/Root.lean` (`split/root/v1`, merged into `g01081`), `Submission.clifford_gaussian_return` is proved in 26 lines from the 5 `accepted` theorems `o001`–`o005`:

```lean
theorem Submission.clifford_gaussian_return : ... := by
  obtain ⟨H, hH, htH, hsH, hnH⟩ := Submission.Clifford.gaussianProfile
  obtain ⟨P, N, hN, hP, hconv⟩ := Submission.Clifford.continueProfile H hH htH hsH hnH
  obtain ⟨J, A, hJ, hA, hparam⟩ := Submission.Clifford.radialParametrizations H P N hH htH
    (fun k hk => ⟨(hP k hk).1, (hP k hk).2.1⟩) hconv
  obtain ⟨g, hchart⟩ := charts_of_slices hN hH (fun k hk => (hP k hk).1) hconv
  have hdisk : disk (slice H) := disk_of_profile hH htH hsH hJ
  have hcone : ∀ k ≥ N, cone k (coneFn k (P k)) :=
    fun k hk => cone_of_profile (hN.trans hk) (hP k hk).1 (hP k hk).2.2 (hA k hk)
  have harea := mean_limit hN hJ hA
    (fun k hk => Submission.Clifford.coneMoment k (P k) (A k) (hN.trans hk) (hA k hk) (hcone k hk))
    hparam
  refine ⟨slice H, N, fun k => coneFn k (P k), g, hdisk, hN, hcone,
    fun k hk => ⟨(hchart.1 k hk).1, (hchart.1 k hk).2⟩, hchart.2, ?_, ?_⟩
  · rw [(Submission.Clifford.areaFormulas H J hJ).1]; exact diskMean_lt_top hJ
  · rw [(Submission.Clifford.areaFormulas H J hJ).1]
    exact harea.congr' (by filter_upwards [eventually_ge_atTop N] with k hk
                           exact ((Submission.Clifford.areaFormulas (P k) (A k) (hA k hk)).2 k (hN.trans hk)).symm)
```

Tracing each of the 5 `accepted` pillars and their accepted subtrees:

1. **`o001` (`Clifford.gaussianProfile`, `accepted` via `s048`: `o167` + reused `o106`, `o109` + `o107`)**:
   - Constructs a profile $H$ with `Admissible H`, `Transverse H` ($\langle y, \nabla_x H(y,s)\rangle > 0$ on $H^{-1}(0) \cap \{s \ge 0, y \neq 0\}$), `Solves 0 H`, and `Nondegenerate H` (trivial kernel of the linearized shrinker Jacobi operator in the symmetric class).
   - **Mechanism**: Uses an explicit rational/Chebyshev trial amplitude built from the fixed coefficient table `Submission/Lib/CliffordFixed.lean` (`U`), certified by `o106` (`trialRealBound`, `accepted`), `o107` (`trialGrowth`, `accepted`), and `o109` (`trialHeight`, `accepted`), enclosed inside a trapping region of first jets by `o167` (`gaussianFirstBarrier`, `accepted`) with nondegeneracy/invertibility along the continuation path (`sharpInverse` in `Submission/Obl/Clifford__gaussianProfile/Prescription.lean`).

2. **`o002` (`Clifford.continueProfile`, `accepted` via `s005`: `o019`, `o020`, `o021` -> `s009`: `o029`–`o036`)**:
   - Continues any nondegenerate transverse Gaussian solution $H$ at $l = 0$ to a family $P_k$ solving `equation (scale k) (P k) = 0` for all $k \ge N$ ($N \ge 2$, both parities) with `SliceConvergence P H` ($C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ convergence of $P_k(\cdot, 1) \to H(\cdot, 1)$).
   - **Mechanism**: Combines uniform interior and asymptotic-collar jet bounds (`o019` `interiorJetBounds`, `o020` `collarJetBounds`, both `accepted`) with a quantitative local graph step (`o021` `localGraphStep`, `accepted` via `o029`–`o036`), which resolves the singular perturbation at the rim $s = 0$ where $4 l s \partial_s^2 + 2(1+l)\partial_s$ degenerates as $l \to 0^+$ and $s \to 0^+$, and extracts a compact edge witness via `Submission/Obl/Clifford__continueProfile/Compact.lean`.

3. **Topological Embeddings & Slice Return (`CliffordReturn.lean`, `CliffordLift.lean`, `CliffordChart.lean`, and `o003` `radialParametrizations`, `accepted`)**:
   - Radial transversality `Transverse` implies that on each slice $s \in [0, 1]$, $H^{-1}(0)$ is a smooth radial graph over the unit 3-sphere $S^3 \subset \mathbb{R}^4$, yielding `Parametrizes H J` and `Parametrizes (P k) (A k)` (`o003` `radialParametrizations`, `accepted`), with $C^1_{\mathrm{loc}}$ convergence `ParamConvergence A J` on $\mathbb{R}^4 \times (0, \infty)$.
   - `CliffordReturn.disk_of_profile` and `CliffordReturn.cone_of_profile` invoke `CliffordLift/Disk.lean` and `CliffordLift/Cone.lean` to build norm-preserving smooth immersions $F : \mathbb{R}^4 \to \mathbb{R}^5$ (`diskMap J`) and $F_k : \mathbb{R}^{k+4} \to \mathbb{R}^{k+5}$ (`coneMap k (A k)`), proving `disk (slice H)` (including the asymptotic `collar`) and `cone k (coneFn k (P k))` for every $k \ge N$.
   - `CliffordChart.charts_of_slices` sets $g_k(x) := P_k(x, 1)$; since `chart k x` has $|Z|^2 = k - 1$ and $l_k(k-1) = 1$, $B_k(\mathrm{chart}_k(x)) = P_k(x, 1) = g_k(x)$ identically, giving exact zero-set/sign equivalence and $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ convergence $g_k \to f$.

4. **Exact Area Identities & Rim-Neck Suppression (`o004` `areaFormulas`, `o005` `coneMoment`, `CliffordMean.mean_limit`, all `accepted`)**:
   - `o004` (`Clifford.areaFormulas`, `accepted`) proves via Mathlib's area/coarea formulas for Lipschitz/smooth immersions (`Submission/Obl/Clifford__areaFormulas/LinkArea.lean`) that:
     $$\mathrm{gaussianArea}(\mathrm{slice}\,H) = \mathrm{diskMean}(J), \qquad \mathrm{sphereArea}_k(\mathrm{coneFn}_k\,P_k) = \mathrm{linkMean}_k(A_k).$$
   - Because `o003` gives $C^1$ convergence $A_k \to J$ only on compact subsets of $\{s > 0\}$ (away from the rim $Z = 0$), passing to the global sphere area limit requires ruling out area concentration near the collapsed rim $|X|^2/(|X|^2+|Z|^2) \approx 1$.
   - `o005` (`Clifford.coneMoment`, `accepted` via `s002`: `o011` `coneTangentField`, `o012` `coneTangentInverse`, `o013` `immersionDensityDeriv`, `o014` `tangentDivergencePullback`) resolves this purely geometrically! Projecting the ambient vector field $(X, 0)$ tangentially onto the minimal cone $B_k^{-1}(0)$ ($H_{B_k} = 0$) and applying the divergence theorem on the Gaussian-weighted cone proves the universal **a priori second-moment bound**:
     $$\int_{\mathbb{R}^{k+4}} \frac{|X(F_k(u))|^2}{|u|^2}\,\bigl|\det DF_k(u)\bigr|\,d\gamma_{k+4}(u) \le \frac{5}{k+4} \int_{\mathbb{R}^{k+4}} \bigl|\det DF_k(u)\bigr|\,d\gamma_{k+4}(u).$$
     Since $|X|^2/|u|^2 \ge (1 - \eta)$ on any rim collar $s \le \eta/(l_k(1-\eta))$, Markov's inequality (`Submission/Lib/CliffordMean.lean`: `absorb`, `cap_error`) shows that the rim contribution to `sphereArea k (B k)` is $O(1/k) \to 0$ **without needing uniform $C^1$ bounds on $A_k$ at $s = 0$**!

### 3.3 The Three Parallel Backup Routes (`s004`, `s011`, `s028`)

In addition to the completed primary route `s001`, `Root.lean` maintains three independent backup routes accounting for the remaining 6 direct children of `root` (`o015`–`o018`, `o038`, `o100`):

- **Route 2 (`s004`, `split/root/v2`): Simultaneous Polynomial Collocation (`o015`–`o018` + `o004`)**:
  - `o015` (`collocationBoxes`, `waiting-children`) produces triangular arrays of symmetric polynomials satisfying finite-mesh collocation tests (`Sampled`) and common uniform derivative bounds (`Control`) up to order $3$ across the rim.
  - **`o016` (`collocationCompactness`, `accepted`)**, **`o017` (`collocationLimit`, `accepted`)**, and **`o018` (`closedSectionCharts`, `accepted`)** extract diagonal/column smooth limits $F$ and $A_k$, verify the nonlinear PDEs via mesh-density passage, construct uniform closed-section charts (`BoundedParamConvergence`) up to $s = 0$, and pass to the area limit via `CliffordMean.mean_limit_of_section` + `o004` (`areaFormulas`, `accepted`).
  - Internally, `o015` has **4 OR-routes**:
    1. `s006` (`v1`): `o022` (`angularGaussian`) + `accepted` `o023`–`o026`; `o022` reduces through `o039 -> o063 -> o091 -> o127` to just **2 open leaves (`o259`, `o260`)**.
    2. `s014` (`v2`): `o046` (`stripDescent`) + `accepted` `o047`–`o051` + reused `o024`–`o026`; `o046` reduces through `o076 -> o096 -> o135` to just **1 open leaf (`o229`)**.
    3. `s024` (`v3`): `o086` (`logStripTrap`) + `accepted` `o083`–`o085`, `o087`, `o088` + reused `o023`–`o026` (frozen log-strip Schauder trap).
    4. `s049` (`v4`): `accepted` `o158`–`o160`, `o162` + **`o161` (`gaussianSecantCore`, `auditing` -> `o312`–`o314`)** + reused `accepted` `o106`, `o109`.

- **Route 3 (`s011`, `split/root/v3`): Dual-Ball Variational Support Certificate (`o038` + `o003`–`o005`)**:
  - `o038` (`triangleSupport`, `waiting-children`) constructs a smooth scale-interpolated family on the triangle satisfying `Quadratic.Tube` and `Variational.ErrorBound`, which `CliffordSupport.Quadratic.profiles` (`Submission/Obl/Root/Support.lean`) converts into `H` and `P k` before feeding into `accepted` `o003`–`o005`.
  - Under `s015`, all 5 direct children of `o038` (`o052`–`o056`) are **100% `accepted`**; `o038` waits solely on reused `o039` (`triangleWindowSolution`), whose only unaccepted leaves are **`o259` and `o260`**.

- **Route 4 (`s028`, `split/root/v4`): Weighted Chebyshev Column Kantorovich Scheme (`o100` + `o003`–`o005`)**:
  - `o100` (`columnEstimate`, `waiting-children`) certifies a Chebyshev polynomial center $U = \text{CliffordTable.model}$ (`Center U`) and a weighted Wiener-algebra column contraction (`ColumnEstimate U`), which `CliffordColumns.profiles_of_column` + `CliffordCusp.extension` (`Submission/Obl/Root/Columns.lean`) extend smoothly across the rim and feed into `accepted` `o003`–`o005`.

---

## 4. Soundness Audit of `o015`, `o038`, `o100` & Case Study of Refuted `o165`

### 4.1 Audit for Vacuous Hypotheses, Circularities, and Hidden Conjectures

We audited the exact Lean types and hypotheses of all `waiting-children` nodes and all `34` `open`/`auditing` leaves across `o015`, `o038`, and `o100`:

1. **Non-Vacuity of Hypotheses (`False → anything` Check — PASSED)**:
   - Every universally quantified hypothesis appearing in the open leaves is provably inhabited and consistent:
     - `CliffordTrialChart.Model CliffordFixed.U a` and `CliffordThinTrial.Sharp a` (`o161`, `o259`, `o260`, `o312`, `o313`): explicitly inhabited by the fixed polynomial table `CliffordFixed.U`, as already machine-checked in `accepted` obligations `o106` (`trialRealBound`), `o109` (`trialHeight`), `o159` (`fixedRadialCharts`), and `o234` (`middleTrialData`).
     - `CliffordLogBudget.Prepared A` and `CliffordLogStrip.Gap A` (`o117`, `o172`, `o237`–`o239`, `o253`, `o273`, `o295`–`o297`, `o299`, `o306`–`o311`, `o315`–`o318`): `Prepared A` packages smoothness, parity, margin `1/100`, coarse patch bounds, and seed residual `10⁻⁴²` of the log-polar profile (`o117` proves existence of `Prepared A` from the accepted `o159`/`o234` trial, and `accepted` `o083` `logStripGap` proves `Prepared A → Gap A`).
     - `CliffordCoupled.Base CliffordTable.model ε u` (`o231`, `o261`–`o264`, `o233`): inhabited in the weighted synthesis algebra by lifting `CliffordTable.model` (`CliffordTable.certified` in `Submission/Lib/CliffordTable.lean`).
   - No leaf contains contradictory numeric intervals, empty domain restrictions, or inconsistent assumptions.

2. **Acyclicity & Reuse Hygiene (Circularity Check — PASSED)**:
   - Every cross-branch `reuse` edge in the DAG was traced topologically:
     - `o038 -> o039` (acyclic DAG sharing between Route `s011` and Route `s004/s006`).
     - Inside `o120` (`logGaugeRim`): `o199` (`s070`), `o200` (`s075`), and `o201` (`s063`) all reuse `o253` (`logFaceReference`). Earlier session notes (`o253` `x0866`/`x1155`) explicitly flagged that proving `o253` via linear iteration from `o120` would create a cycle `o253 <-> o120`; the active `auditing` split `s078` (`g01120`) on `o253` **completely avoids `o120`**, reusing only `accepted` `o168` (`middleReferenceBounds`) plus self-contained trial comparison (`o309`–`o311`). Similarly, `o200 -> {o253, o199, o254}` and `o254 -> o275 <- o199` form a strict topological order `o253 < o275 < {o199, o254} < o200`.

3. **Absence of Unproved Analytic Conjectures (PASSED)**:
   - Every analytical theorem (elliptic regularity, Schauder theory, degenerate Bessel/Jacobi operators at $s = 0$ and $x \in \{0,1\}$, compactness, implicit function theorem, Hausdorff area formulas, tangential divergence moment inequality) is **already `accepted` in Lean**. Every remaining `open`/`auditing` obligation is a concrete quantitative estimate (finite rational/dyadic grid enclosure, Chebyshev moment bound, or barrier/secant comparison with explicit rational constants).

### 4.2 Case Study: Formal Refutation of `o165` (`Clifford.columnRadialResponse`) and How `o100` (`s061`) Routed Around It

The single `refuted` node in the tree—`o165` (`Clifford.columnRadialResponse`, refuted in gate `g00656` by session `x0587` and independently confirmed by `x0589`)—illustrates both the mathematical rigor of the formalization and the clean design of `o100` (`Clifford.columnEstimate`):

1. **Why `o165` Was False in Split `s053`**:
   - `o100` existentially quantifies over the weighted Banach algebra norm $B$ in `ColumnEstimate U`. However, the first split `s053` (`o163`–`o166`) prematurely specialized $B$ to the pure total-degree Gevrey-$1/2$ Chebyshev weight
     $$W_{\text{old}}(m, i, j) = \exp\!\bigl(\varepsilon\sqrt{m + i + j}\bigr)$$
     (where $m$ is the scale-parameter degree in $t = l/\varepsilon$, $i$ is the radial Chebyshev degree in $T_i(2s-1)$, and $j$ is the angular Chebyshev degree in $T_j(2x-1)$), and asked in `o165` for a one-shot $1/4$-contraction (`Respond`) on all low-angular-degree ($j \le 8$) compatible kernel supports for sufficiently small $\varepsilon > 0$.
   - **Boundary-Layer Resonance at the Rim $(l, s) = (0, 1)$**: At $l = 0, s = 1$, the radial diffusion weight $k(l,s) = (1-s)(1-s+lcs)$ vanishes identically, and exact differentiation of `CliffordColumns.program` yields a rigid algebraic relation between the first- and second-order radial symbols:
     $$A_0(x) = -\frac{c}{2} B_0(x) = -2 c f(1,x)^2 N(1,x), \qquad c = \frac{3}{16}.$$
   - Session `x0587` tested singleton compatible supports $S_n = \{(0, n, 0)\}$ ($Q_n = T_n(2s-1)$, weight $D_n = \exp(\varepsilon\sqrt{n})$) against localized Fourier/Chebyshev windows at scales $l = r/n \in [0, \varepsilon]$ for dyadic radii $r = 2^\nu \in [n^{3/8}, n^{7/16}]$ using the smooth compactly supported test profile $\varphi(t) = (1-t)\max(1-t^2, 0)^4$, which satisfies $\varphi(0) = 1$ and $\varphi'(0) = -1$, i.e., **$\varphi(0) + \varphi'(0) = 0$**.
   - Because $\varphi(0) + \varphi'(0) = 0$ and $A_0 + \frac{c}{2}B_0 = 0$, the leading $O(1)$ boundary contribution of the linearized operator $L(v)$ at $(l,s) = (0,1)$ **cancels identically**, leaving only $O(|i-n|/r)$ commutator terms per dyadic shell:
     $$\frac{1}{6} \le C \sum_{|i - n| \le 2r} \frac{|i - n|}{r}\,\|g_i\|_*.$$
   - Because $W_{\text{old}}(0, i, 0) = \exp(\varepsilon\sqrt{i})$ has radial exponent slope $\frac{d}{di}(\varepsilon\sqrt{i}) = \frac{\varepsilon}{2\sqrt{i}} \ll r^{-1}$ on $r \le n^{7/16}$, the weight ratio $W_{\text{old}}(0,i,0)/W_{\text{old}}(0,n,0) = 1 + o(1)$ provides **no exponential decay across dyadic shells**! Summing over the $\sim \frac{1}{16}\log_2 n$ disjoint dyadic shells in $[n^{3/8}, n^{7/16}]$ yields $\Omega(\log n) \le 4 C (1500 + o(1))$, a formal contradiction in Lean for $n \gg 1$ at every fixed $\varepsilon > 0$.

2. **How Replacement Split `s061` (`split/o100/v2`) Cleanly Fixed It**:
   - Because `o100` itself existentially quantifies over the Banach norm, `o100` remained completely valid; `s053` was rejected (`o163`, `o164`, `o166` marked `superseded`; `o165` marked `refuted`) and replaced by machine-checked split **`s061`** (`Submission/Obl/Clifford__columnEstimate.lean`), which introduced two coordinated improvements:
     1. **Airy-Renormalized Radial Weight (`W ε`)**: For $j \le 8$, `s061` sets $u = \max(i, 2j)$, $N_\varepsilon = \varepsilon^{-3/2}$, and
        $$W_\varepsilon(m, i, j) = \exp\!\left(\varepsilon\sqrt{m + u + j} + \frac{3}{5}\Bigl((N_\varepsilon + u)^{2/3} - N_\varepsilon^{2/3}\Bigr)\right)\left(\frac{13}{10}\right)^j.$$
        This weight remains submultiplicative (`k ≤ i + j → W(k) ≤ W(i)W(j)` by concavity of $y \mapsto (N+y)^{2/3} - N^{2/3}$), dominates $\exp(\varepsilon\sqrt{m+i+j})$, converges modewise to $(13/10)^j$ as $\varepsilon \to 0^+$, and crucially supplies an **Airy radial slope** $F'(n) = \frac{2}{5}(N_\varepsilon + n)^{-1/3}$. Shifting the periodic radial contour by $\eta \asymp (N_\varepsilon + n)^{-1/3}$ breaks the $\varphi(0) + \varphi'(0) = 0$ cancellation at the rim and matches the Airy scaling $n \sim \varepsilon^{-3/2}$ of the turning-point layer $s = 1 - O(l)$, making the dyadic shell sum uniformly bounded!
     2. **Relaxed $0.99$-Contractive Trial + Neumann Iteration (`Stencil.Profile.relaxed`)**: Instead of demanding a single-step $1/4$ residual bound, `s061` asks only for `a + r ≤ 99/100` (`o232` for $j \le 8$, `o233` for $j > 8$), iterates the weak trial $300$ times (`0.99^300 < 0.05`) inside the verified glue `Submission/Obl/Clifford__columnEstimate/Stencil/`, and pairs it with the start-corrected scalar budget `o231` (`columnProfileBudget`). Under `o232` (`s069`), the asymptotic positive-scale Airy tail **`o265` (`Clifford.radialPositiveTail`) is already `accepted` in Lean** (`g01028`), confirming formally that the Airy-renormalized weight eliminates the `o165` obstruction!

---

## 5. Summary of Verification Hygiene & Trusted Check Invariants

- **Protected Files Unmodified**: `Challenge.lean`, `ChallengeDeps.lean`, `config.json`, `lakefile.toml`, and `lean-toolchain` match their frozen SHA-256 digests identically.
- **Transitive Closure Audit on `g01081` (`s001` Root Candidate)**:
  - `Solution.lean` proves `theorem clifford_gaussian_return` via `exact Submission.clifford_gaussian_return`.
  - Transitive local import traversal from `Submission/Obl/Root.lean` reaches **`1,033` files** (`ChallengeDeps.lean` + `1,032` files under `Submission/`), touching **`64` `Submission.Obl.Clifford__*` modules**—every single one of which has `state == "accepted"` in `tree.json`.
  - Automated token scan across all `1,033` files confirms **zero** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, or `native_decide`.
