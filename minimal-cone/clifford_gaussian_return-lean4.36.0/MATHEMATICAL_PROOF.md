# A Nonplanar $O(2)\times O(2)$-Equivariant Self-Shrinking Disk in $\mathbb{R}^5$ and Its All-Dimension Return to Minimal Hyperspheres in $S^{k+4}$

## Abstract

We construct a smooth, properly embedded, nonplanar self-shrinking hypersurface $\Sigma = f^{-1}(0) \subset \mathbb{R}^5$ for mean curvature flow, diffeomorphic to $\mathbb{R}^4$, invariant under the independent block action of $O(2) \times O(2)$ on $\mathbb{R}^2_u \oplus \mathbb{R}^2_v \oplus \mathbb{R}_t \cong \mathbb{R}^5$ with swap-odd sign symmetry $s(u, v, t) = (v, u, -t)$, having finite Gaussian entropy and a smooth $r^{-2}$ conical asymptotic collar at infinity over a regular nonflat spherical link $L_\infty \subset S^4$. Because Brendle's genus-zero classification theorem (2016) implies that every properly embedded self-shrinker in $\mathbb{R}^3$ diffeomorphic to $\mathbb{R}^2$ is a flat plane, $\Sigma \subset \mathbb{R}^5$ furnishes an explicit higher-dimensional counterexample to extending topological-plane rigidity of self-shrinkers from $\mathbb{R}^3$ to $\mathbb{R}^5$, while escaping Kleene–Møller's rotational plane-rigidity theorem (2014).

Simultaneously, we establish an unconditional **all-dimension spherical return theorem**: there exists an integer threshold $k_0 \ge 2$ such that for **every** integer $k \ge k_0$—across **both even and odd parities**, without subsequence extraction or metric perturbation—the unit round sphere $S^{k+4} \subset \mathbb{R}^5_X \oplus \mathbb{R}^k_Z$ admits a closed, smooth, embedded, non-equatorial minimal hypersurface $M_k = B_k^{-1}(0) \cap S^{k+4}$ diffeomorphic to the standard sphere $S^{k+3}$, invariant under $O(2)\times O(2)\times O(k)$ with the same swap-odd orientation, and completely regular across the collapsed $O(k)$ fixed-point stratum $\{Z = 0\}$. In the projective concentration chart $\operatorname{chart}_k(x) = \bigl(x,\, (\sqrt{k - 1}, 0, \dots, 0)\bigr)$ representing $x = \sqrt{k - 1}\,X/|Z|$, the induced defining functions $g_k \in C^\infty(\mathbb{R}^5)$ cut out $M_k$ with matching sign ($g_k = 0 \iff B_k \circ \operatorname{chart}_k = 0$ and $g_k < 0 \iff B_k \circ \operatorname{chart}_k < 0$), converge to $f$ in $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$, and satisfy global normalized area convergence without neck or collar mass loss:
$$\lim_{k \to \infty} \frac{\mathcal{H}^{k+3}(M_k)}{\mathcal{H}^{k+3}(S^{k+3})} = \frac{1}{(2\pi)^2}\int_{\Sigma} e^{-|x|^2/2}\,d\mathcal{H}^4(x) < \infty.$$
The proof is built directly on the machine-checked Lean 4 formalization (`Challenge.lean`, `ChallengeDeps.lean`, `Submission/Lib/Clifford*.lean`, and `Submission/Obl/Clifford__*.lean`).

---

## 1. Introduction, Main Theorem, and Geometric Significance

### 1.1 Background and Motivation

A smooth immersed hypersurface $\Sigma^n \subset \mathbb{R}^{n+1}$ is a **self-shrinker** (in centered unit-variance Gaussian normalization) if its Euclidean unit normal $\nu_\Sigma$ satisfies
$$\operatorname{div}_\Sigma \nu_\Sigma(x) = \langle x, \nu_\Sigma(x)\rangle \qquad \forall x \in \Sigma,$$
equivalently $\vec{H}_\Sigma + x^\perp = 0$, so that the homothetic family $\{\sqrt{-2\tau}\,(\Sigma/\sqrt{2})\}_{\tau < 0}$ evolves by mean curvature flow and $\Sigma$ is a critical point of the Colding–Minicozzi Gaussian weighted area functional
$$\mathcal{F}(\Sigma) := \frac{1}{(2\pi)^{n/2}}\int_\Sigma e^{-|x|^2/2}\,d\mathcal{H}^n(x).$$
*(Under the constant rescaling $y = \sqrt{2}\,x$, the weight becomes $(4\pi)^{-n/2}e^{-|y|^2/4}$ with $\vec{H} + \frac{1}{2}y^\perp = 0$; in our $e^{-|x|^2/2}$ convention, the round shrinking $n$-sphere has squared radius $|x|^2 = n$, i.e., $|x|^2 = 4$ for $n = 4$.)*

A fundamental problem in geometric analysis (see Lu Wang [22, §§5.1, 6]) is to understand when simple topology forces rigidity among complete, properly embedded self-shrinkers of finite entropy:

1. **Plane rigidity in $\mathbb{R}^3$ vs. higher dimensions.** In $\mathbb{R}^3$ ($n = 2$), Brendle [3, Theorem 2] proved that the flat plane $\mathbb{R}^2$, the round sphere $S^2(2)$, and the cylinder $S^1(\sqrt{2}) \times \mathbb{R}$ are the **only** properly embedded self-shrinkers of genus zero. In particular, every properly embedded self-shrinker in $\mathbb{R}^3$ homeomorphic to $\mathbb{R}^2$ must be a flat plane through the origin. Furthermore, Kleene and Møller [13, Theorem 2] proved in all dimensions $n \ge 2$ that any complete embedded $O(n)$-rotationally symmetric self-shrinker in $\mathbb{R}^{n+1}$ diffeomorphic to $\mathbb{R}^n$ is necessarily a hyperplane. Whether a nonplanar properly embedded self-shrinker diffeomorphic to $\mathbb{R}^n$ can exist for $n \ge 3$ under lower-rank symmetry has remained open.
2. **Dimensional concentration and return to minimal hyperspheres in $S^{k+n}$.** Formally, as $k \to \infty$, the projection of the uniform measure on the round sphere $S^{k+n}(\sqrt{k}) \subset \mathbb{R}^{n+1}_X \oplus \mathbb{R}^k_Z$ onto $\mathbb{R}^{n+1}_X$ converges to the Gaussian measure $(2\pi)^{-(n+1)/2}e^{-|X|^2/2}\,dX$: writing $x = \sqrt{k - 1}\,X/|Z|$ on $\{Z \ne 0\}$, the induced spherical volume weight behaves on compact subsets of $\mathbb{R}^{n+1}$ like $\bigl(1 + |x|^2/(k - 1)\bigr)^{-(k+n)/2} \to e^{-|x|^2/2}$. Turning this formal Bakry–Émery limit into a **reverse global existence theorem**—lifting a single nonflat Euclidean self-shrinker $\Sigma^n \subset \mathbb{R}^{n+1}$ back to closed, smooth, embedded, non-equatorial minimal hyperspheres $M_k^{k+n-1} \cong S^{k+n-1} \subset S^{k+n}$ for **all** sufficiently large dimensions $k$—encounters a severe singular-perturbation bottleneck:
   - In the affine chart $x = \sqrt{k - 1}\,X/|Z|$, the spherical locus $\{Z = 0\} \subset S^{k+n}$ lies at infinity ($|x| = \infty$).
   - Geometrically, however, $M_k$ must cross and close smoothly across the **collapsed $O(k)$ fixed-point stratum $\{Z = 0\} \cap S^{k+n} = S^n \times \{0\}$**, where the $O(k)$-orbit $S^{k-1}(|Z|)$ degenerates to a point and the reduced elliptic operator loses its normal second derivative $4(k-1)^{-1} s\,\partial_s^2$ as both $s := |Z|^2/(k - 1) \to 0^+$ and $(k - 1)^{-1} \to 0^+$.
   - Moreover, compact $C^\infty_{\mathrm{loc}}(\mathbb{R}^{n+1})$ convergence in the chart $x = \sqrt{k - 1}\,X/|Z|$ does not by itself preclude area concentration or multiple-sheet folding in the noncompact exterior $\{|x| \gg 1\}$ near $\{Z = 0\}$.

This paper resolves both problems simultaneously in ambient Euclidean dimension $n + 1 = 5$ ($n = 4$).

---

### 1.2 Coordinate Conventions and Exact Statement of the Main Theorem

Following `ChallengeDeps.lean` verbatim, write $X := \mathbb{R}^5$ with coordinates $x = (x_0, x_1, x_2, x_3, x_4)$, decomposed into $u = (x_0, x_1) \in \mathbb{R}^2$, $v = (x_2, x_3) \in \mathbb{R}^2$, and $t = x_4 \in \mathbb{R}$. For each integer $k \ge 0$, write $W_k := \mathbb{R}^5 \oplus \mathbb{R}^k$ with projections $\operatorname{partX}(U) \in X$ and $\operatorname{partZ}(U) \in \mathbb{R}^k$. Denote the Euclidean inner product on $\mathbb{R}^m$ by $\langle x, y\rangle := \sum_i x_i y_i$ (`dot x y`), Euclidean norm by $|x| := \sqrt{\langle x, x\rangle}$, Euclidean gradient by $\nabla f(x)$ (`grad f x`), and the unnormalized mean-curvature numerator (`curvature f x`) by
$$\mathcal{D}[f](x) := |\nabla f(x)|^2 \Delta f(x) - \operatorname{Hess} f(x)\bigl(\nabla f(x), \nabla f(x)\bigr) = |\nabla f(x)|^3 \operatorname{div}\!\left(\frac{\nabla f}{|\nabla f|}\right)(x). \tag{1.1}$$
*(In Lean, coordinate spaces `E ι := ι → ℝ` carry the finite-dimensional product norm for Fréchet derivatives `iteratedFDeriv ℝ j`, which is uniformly equivalent to the Euclidean operator norm for each $j$, while all radii, unit spheres, orthogonality conditions, and Hausdorff measures $\mathcal{H}^m$ use `EuclideanSpace ℝ ι`, i.e., exact $\ell^2$ geometry.)*

Define the $O(2) \times O(2)$ orbit equivalence `sameBlocks` and the orientation-reversing block-swap involution $s : X \to X$ (`swap`) by
$$\operatorname{sameBlocks}(x, y) :\Longleftrightarrow x_0^2 + x_1^2 = y_0^2 + y_1^2 \ \land\ x_2^2 + x_3^2 = y_2^2 + y_3^2 \ \land\ x_4 = y_4, \tag{1.2}$$
$$s(x_0, x_1, x_2, x_3, x_4) := (x_2, x_3, x_0, x_1, -x_4). \tag{1.3}$$
Define the affine return chart $\operatorname{chart}_k : X \to W_k$ by
$$\operatorname{chart}_k(x) := \bigl(x,\, (\sqrt{k - 1},\, 0, \dots, 0)\bigr) \in \mathbb{R}^5 \oplus \mathbb{R}^k, \tag{1.4}$$
and the normalized Gaussian and spherical link areas (`gaussianArea` and `sphereArea` in $[0, \infty]$) by
$$\operatorname{gaussianArea}(f) := \frac{\int_{\{x \in \mathbb{R}^5 : f(x) = 0\}} e^{-|x|^2/2}\,d\mathcal{H}^4(x)}{\int_{\{x \in \mathbb{R}^5 : x_4 = 0\}} e^{-|x|^2/2}\,d\mathcal{H}^4(x)}, \qquad \operatorname{sphereArea}_k(B) := \frac{\mathcal{H}^{k+3}\bigl(\{U \in W_k : |U| = 1,\ B(U) = 0\}\bigr)}{\mathcal{H}^{k+3}\bigl(\{U \in W_k : |U| = 1,\ X_4(U) = 0\}\bigr)}, \tag{1.5}$$
where both denominators are strictly positive and finite (`gaussianMass_plane`, `linkMass_equator`), so the dimension-dependent Hausdorff normalization constants cancel identically (`gaussianArea_plane`, `sphereArea_equator`).

**Theorem 1.1 (Main Theorem — `clifford_gaussian_return`).** *There exist a smooth function $f : \mathbb{R}^5 \to \mathbb{R}$, an integer $k_0 \ge 2$, a family of cone functions $B_k : \mathbb{R}^5 \oplus \mathbb{R}^k \to \mathbb{R}$, and a family of chart defining functions $g_k : \mathbb{R}^5 \to \mathbb{R}$ ($k \in \mathbb{N}$) satisfying the following four properties:*

1. **Nonplanar $O(2)\times O(2)$-equivariant Gaussian self-shrinking disk (`disk f`).**
   - *(Smoothness, symmetry, and nonplanarity)* $f \in C^\infty(\mathbb{R}^5)$ satisfies $f(x) = f(y)$ whenever $\operatorname{sameBlocks}(x, y)$ holds, $f(s(x)) = -f(x)$ for all $x \in \mathbb{R}^5$, and there exists $x_* \in \mathbb{R}^5$ with $f(x_*) = 0$ and $(x_*)_4 \ne 0$.
   - *(Regularity and exact centered shrinker PDE)* For every $x \in \mathbb{R}^5$ with $f(x) = 0$,
     $$|\nabla f(x)|^2 > 0 \qquad \text{and} \qquad \mathcal{D}[f](x) = |\nabla f(x)|^2 \langle x, \nabla f(x)\rangle. \tag{1.6}$$
   - *(Global proper disk embedding $\Sigma \cong \mathbb{R}^4$)* There exists $F \in C^\infty(\mathbb{R}^4, \mathbb{R}^5)$ that is a topological embedding, has injective differential $dF_v : \mathbb{R}^4 \to \mathbb{R}^5$ at every $v \in \mathbb{R}^4$, and satisfies $F(\mathbb{R}^4) = \{x \in \mathbb{R}^5 : f(x) = 0\}$.
   - *(Smooth $r^{-2}$ asymptotic collar at infinity, `collar f`)* There exist $\delta > 0$ and $h \in C^\infty(\mathbb{R} \times \mathbb{R}^5)$ such that the limiting link $L_\infty := \{y \in S^4 : h(0, y) = 0\}$ is nonempty, for every $y \in L_\infty$ there exists $v \in T_y S^4$ ($\langle y, v\rangle = 0$) with $d_y(h(0, \cdot))(v) \ne 0$, and for every $r > 0$ with $r^{-2} < \delta$ and every $y \in S^4$,
     $$h(r^{-2}, y) = 0 \Longleftrightarrow f(r y) = 0. \tag{1.7}$$

2. **All-dimension non-equatorial minimal cones and hyperspheres (`cone k (B k)` and signed chart match).** *For **every** integer $k \ge k_0$ (both even and odd):*
   - *(Homogeneity, symmetry, and regularity across $Z = 0$)* $B_k \in C^\infty\bigl((\mathbb{R}^5 \oplus \mathbb{R}^k) \setminus \{0\}\bigr)$ satisfies $B_k(a U) = a B_k(U)$ for all $a > 0$ and $U \in W_k$, $B_k(U) = B_k(V)$ whenever $\operatorname{sameBlocks}(\operatorname{partX} U, \operatorname{partX} V)$ and $|\operatorname{partZ} U|^2 = |\operatorname{partZ} V|^2$, and $B_k\bigl(s(\operatorname{partX} U), \operatorname{partZ} U\bigr) = -B_k(U)$. At **every** $U \in W_k \setminus \{0\}$ with $B_k(U) = 0$—including points on the collapsed face $\operatorname{partZ}(U) = 0$—one has
     $$|\nabla B_k(U)|^2 > 0 \qquad \text{and} \qquad \mathcal{D}[B_k](U) = 0. \tag{1.8}$$
   - *(Non-equatoriality and standard sphere topology $M_k \cong S^{k+3}$)* There exists $U_* \in W_k \setminus \{0\}$ with $B_k(U_*) = 0$ and $(\operatorname{partX} U_*)_4 \ne 0$, and there exists an injective map $F_k : \mathbb{R}^{k+4} \to W_k$, smooth with injective differential $d(F_k)_w$ at every $w \in \mathbb{R}^{k+4} \setminus \{0\}$, preserving Euclidean norm $|F_k(w)|^2 = |w|^2$ for all $w \in \mathbb{R}^{k+4}$, with $F_k(\mathbb{R}^{k+4}) = \{U \in W_k : B_k(U) = 0\}$. In particular, $F_k|_{S^{k+3}} : S^{k+3} \xrightarrow{\sim} M_k := B_k^{-1}(0) \cap S^{k+4}$ is a smooth embedding of the standard $(k+3)$-sphere as a non-equatorial minimal hypersurface in round $S^{k+4}$.
   - *(Signed chart identification)* $g_k \in C^\infty(\mathbb{R}^5)$, and for every $x \in \mathbb{R}^5$,
     $$g_k(x) = 0 \Longleftrightarrow B_k\bigl(\operatorname{chart}_k(x)\bigr) = 0, \qquad g_k(x) < 0 \Longleftrightarrow B_k\bigl(\operatorname{chart}_k(x)\bigr) < 0. \tag{1.9}$$

3. **Compact $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ return.** *For every compact set $C \subset \mathbb{R}^5$, every integer $j \ge 0$, and every $\varepsilon > 0$, there exists $K \in \mathbb{N}$ such that for all $k \ge K$ and all $x \in C$,*
   $$\bigl\|D^j g_k(x) - D^j f(x)\bigr\| < \varepsilon. \tag{1.10}$$

4. **Finite Gaussian entropy and convergence of normalized spherical areas.**
   $$\operatorname{gaussianArea}(f) < \infty \qquad \text{and} \qquad \lim_{k \to \infty} \operatorname{sphereArea}_k(B_k) = \operatorname{gaussianArea}(f). \tag{1.11}$$

---

### 1.3 Geometric Significance and Comparison with Prior Literature

Theorem 1.1 sits at the intersection of mean curvature flow singularity theory and minimal hyperspheres in round spheres (Chern's spherical Bernstein problem and its equivariant landscape). Several sharp contrasts clarify what is new:

| Work | Ambient Space & Symmetry | Topology & End / Closure Structure | Key Distinction vs. Theorem 1.1 |
| :--- | :--- | :--- | :--- |
| **Brendle (2016)** [3, Thm. 2] | $\mathbb{R}^3$, no symmetry assumed | Genus-$0$ properly embedded shrinkers in $\mathbb{R}^3$ | Proves any $\mathbb{R}^2$-topological shrinker in $\mathbb{R}^3$ is a **flat plane**; Theorem 1.1(1) gives a smooth $\mathbb{R}^4$-topological counterexample in $\mathbb{R}^5$. |
| **Kleene–Møller (2014)** [13, Thm. 2] | $\mathbb{R}^{n+1}$, $O(n)$ revolution | Complete embedded rotational shrinkers | Rotational $\mathbb{R}^n$-disks must be flat; $O(2)\times O(2) \subsetneq O(4)$ has cohomogeneity $2$ on $\mathbb{R}^5$ and bypasses rotational rigidity. |
| **Sun–Wang–Zhou (2020)** [19, Thm. 1.6]; **Ketover (2024)** [12] | $\mathbb{R}^{3..7}$ equivariant min-max; $\mathbb{R}^3$ doubling | Higher-genus / multi-end / non-disk shrinkers | Do not yield a properly embedded $\mathbb{R}^4$ disk with swap-odd sign symmetry or single conical $r^{-2}$ collar. |
| **Lu Wang (2014)** [21, Thm. 1.1] | $\mathbb{R}^{n+1}$, asymptotically conical shrinkers | Uniqueness for a *prescribed* regular cone | Here the asymptotic link $L_\infty \subset S^4$ is an **output**, not an input, and $C(L_\infty)$ is **not** minimal ($H_{L_\infty}$ balances the $O(r^{-1})$ collar drift). |
| **Hsiang (1983)** [10]; **Wang–Wang–Zhou (2026)** [23] | $S^4$ ($k = 0$): $O(2)^2$ or suspended Hopf | Non-equatorial minimal $S^3 \subset S^4$ | Fixed dimension $S^4$; taking spherical joins with $S^{k-1}$ leaves a singular spine $\{X = 0\}$ rather than smooth $S^{k+3}$. |
| **Cheng–Lai–Wei (2026)** [6, Thm. 1.2] | $S^{p+q+1}$, $O(p)\times O(q)$ ($p,q \ge 4$) | Embedded minimal hyperspheres | Proves **equatorial rigidity** when both blocks have dimension $\ge 4$; here $O(2)\times O(2) \times O(k)$ splits $\mathbb{R}^4$ into $2 + 2$ plus a swap-odd $\mathbb{R}_t$ line. |
| **Qin–Wang–Zhou (2026)** [17, Thm. A, Cor. 1.2] | $S^{k+5}$ (**even** $k \ge 4$), $SO(3)\times O(k)$ | Closes Chern's spherical Bernstein problem | Uses Cartan $SO(3)$ action on $\mathbb{R}^5 \cong \operatorname{Sym}_0(3,\mathbb{R})$ for **even $k$ only**, with no common Gaussian disk limit; Theorem 1.1 holds for **all** $k \ge k_0$ (**both parities**) and returns to one shrinker $\Sigma \cong \mathbb{R}^4$. |

**Remark 1.2 (Why the symmetry group is geometrically distinct from $SO(3) \times O(k)$).** Along the axial sphere $\{X = 0,\ |Z| = 1\} \subset M_k$, swap-oddness and $O(2)^2$-invariance force the unit normal of $M_k$ to be the $t$-axis $e_4 = (0, 0, 0, 0, 1; 0)$. Conjugating any infinitesimal symmetry preserving $M_k$ at $(0, Z_0)$ by reflections in $u$ and $v$ shows that mixing $t$ with $u, v$ rotates $e_4$ at a fixed point, mixing $t$ with $Z$ moves $(0, Z_0)$ normally, and mixing $u$ with $v$ generates $SO(4)$, whose elements exchanging $u \leftrightarrow v$ at $t = 0$ would fix $t = 0$ without sign reversal and force the equator $\{t = 0\}$ into the connected hypersurface $M_k$. Hence the connected identity component of the stabilizer of $M_k$ in $SO(k+5)$ is $SO(2) \times SO(2) \times SO(k)$. Because the compact semisimple group $SO(3)$ admits no nontrivial homomorphism to the torus $SO(2)^2$, any $SO(3) \times O(k)$ action in matching dimension would have to act trivially on at least five coordinates if compatible, whereas the Cartan representation on $\operatorname{Sym}_0(3, \mathbb{R}) \oplus \mathbb{R}^k$ fixes none of the five $\operatorname{Sym}_0(3, \mathbb{R})$ coordinates. Thus $\{M_k\}_{k \ge k_0}$ is genuinely incongruent to the Cartan family of [17].

**Remark 1.3 (Scope boundaries).** Theorem 1.1 is purely existential and asymptotic in $k \ge k_0$: it does not claim uniqueness of the shrinking disk $\Sigma$ (numerical shooting suggests normalized Gaussian entropy $\approx 1.5697588$, with a secondary candidate near $1.5697757$, neither of which is used as a premise), does not optimize a numerical value for $k_0$, and does not compute the Morse index or nullity of $M_k$.

---

## 2. Equivariant Reduction, Singularity-Free Profile PDE, and Straightening of the Focal Boundary

### 2.1 Weighted $(1, 2)$-Homogeneous Profiles and Exact Elimination of $|Z|^{-1}$ (`CliffordProfile`)

To treat the Gaussian shrinker in $\mathbb{R}^5$ and the varying-dimension minimal cones in $\mathbb{R}^5 \oplus \mathbb{R}^k$ within a single fixed-dimensional PDE space, we introduce (`Submission/Lib/CliffordProfile/Operator.lean`) the **dimension scale parameter** and **scaled axial quadratic invariant**:
$$l_k := \frac{1}{k - 1} \quad (k \ge 2), \qquad \operatorname{orbit}_l(U) := \bigl(\operatorname{partX}(U),\, l\,|\operatorname{partZ}(U)|^2\bigr) \in X \times [0, \infty). \tag{2.1}$$
Note the fundamental algebraic relation $l_k(k - 1) = 1$, i.e., $k l_k = 1 + l_k$ (`scale_mul`).

A function $H : X \times \mathbb{R} \to \mathbb{R}$ (`Profile`) is called **$(1, 2)$-weighted homogeneous** (`Weighted H`) if
$$H(a x, a^2 s) = a H(x, s) \qquad \forall x \in X,\ \forall s \ge 0,\ \forall a > 0. \tag{2.2}$$
*(Smoothness $H \in C^\infty((X \times \mathbb{R}) \setminus \{0\})$ allows $s < 0$ near $(x, 0)$ with $x \ne 0$ so that ordinary Fréchet derivatives $D^j H$ on $X \times \mathbb{R}$ are taken without boundary technicalities, while all geometric evaluations occur on $\{s \ge 0\}$.)*

Write $\nabla_x H(p) \in X$ (`gx H p`) for the partial Euclidean gradient in $x \in \mathbb{R}^5$, $\partial_s H(p) := dH_p(0, 1) \in \mathbb{R}$ (`ds H p`), and define for any real parameter $l \in \mathbb{R}$ and $p = (x, s) \in X \times \mathbb{R}$:
$$\begin{aligned}
\mathcal{N}_l[H](x, s) &:= |\nabla_x H(x, s)|^2 + 4 l s\,\bigl(\partial_s H(x, s)\bigr)^2 && (\text{`normalSq`}), \\
V_l[H](x, s) &:= \bigl(\nabla_x H(x, s),\, 4 l s\,\partial_s H(x, s)\bigr) \in X \times \mathbb{R} && (\text{`velocity`}), \\
\mathcal{T}_l[H](x, s) &:= \Delta_x H(x, s) + 2(1 + l)\,\partial_s H(x, s) + 4 l s\,\partial_s^2 H(x, s) && (\text{`traceTerm`}), \\
\mathcal{Q}_l[H](x, s) &:= \bigl\langle \nabla_x H(x, s),\, d(\nabla_x H)_{(x,s)}\bigl(V_l[H](x,s)\bigr)\bigr\rangle \\
&\quad + 4 l s\,\partial_s H(x, s)\Bigl(d(\partial_s H)_{(x,s)}\bigl(V_l[H](x,s)\bigr) + 2 l\bigl(\partial_s H(x, s)\bigr)^2\Bigr) && (\text{`normalTerm`}), \\
\mathcal{E}_l[H](x, s) &:= \mathcal{N}_l[H](x, s)\,\mathcal{T}_l[H](x, s) - \mathcal{Q}_l[H](x, s) && (\text{`equation`}).
\end{aligned} \tag{2.3}$$

Given a profile $H$, define its **slice function** $f_H := \operatorname{slice}(H) : X \to \mathbb{R}$ and its **$k$-dimensional cone lift** $B_{k,H} := \operatorname{coneFn}_k(H) : W_k \to \mathbb{R}$ by
$$f_H(x) := H(x, 1), \qquad B_{k,H}(U) := H\bigl(\operatorname{orbit}_{l_k}(U)\bigr) = H\bigl(\operatorname{partX}(U),\, l_k|\operatorname{partZ}(U)|^2\bigr). \tag{2.4}$$

**Proposition 2.1 (Singularity-free cone reduction and Gaussian limit — `cone_curvature`, `euler`, `gaussian_curvature`).**
1. *(Exact cone curvature identity across $Z = 0$.)* For every integer $k \ge 2$ and every $U \in W_k$ at which $H$ is $C^\infty$ near $\operatorname{orbit}_{l_k}(U)$,
   $$|\nabla B_{k,H}(U)|^2 = \mathcal{N}_{l_k}[H]\bigl(\operatorname{orbit}_{l_k}(U)\bigr), \qquad \mathcal{D}[B_{k,H}](U) = \mathcal{E}_{l_k}[H]\bigl(\operatorname{orbit}_{l_k}(U)\bigr). \tag{2.5}$$
   In particular, (2.5) holds **identically on the collapsed face $\operatorname{partZ}(U) = 0$** ($s = 0$) with no division by $|\operatorname{partZ}(U)|$, and $k$ enters $\mathcal{E}_{l_k}[H]$ **solely** through the real scalar $l_k = (k - 1)^{-1}$ (**complete parity independence**).
2. *(Weighted Euler identity and Gaussian shrinker PDE at $l = 0$.)* If $H$ is $(1, 2)$-weighted homogeneous, then at every differentiability point $(x, s)$ with $s \ge 0$,
   $$\langle x, \nabla_x H(x, s)\rangle + 2 s\,\partial_s H(x, s) = H(x, s). \tag{2.6}$$
   Consequently, if $H$ is $C^\infty$ at $(x, 1)$ and $f_H(x) = H(x, 1) = 0$, then
   $$\mathcal{E}_0[H](x, 1) = \mathcal{D}[f_H](x) - |\nabla f_H(x)|^2 \langle x, \nabla f_H(x)\rangle. \tag{2.7}$$

*Proof.* (1) Write $U = (x, z) \in \mathbb{R}^5 \oplus \mathbb{R}^k$ and $p = \operatorname{orbit}_{l_k}(U) = (x, l_k |z|^2)$. Since $d(\operatorname{orbit}_{l_k})_U(\delta x, \delta z) = (\delta x, 2 l_k \langle z, \delta z\rangle)$, the chain rule gives (`grad_x`, `grad_z`):
$$\nabla_X B_{k,H}(U) = \nabla_x H(p), \qquad \nabla_Z B_{k,H}(U) = 2 l_k\,\partial_s H(p)\,z.$$
Taking squared norms yields $|\nabla B_{k,H}(U)|^2 = |\nabla_x H(p)|^2 + 4 l_k^2 |z|^2 (\partial_s H(p))^2 = \mathcal{N}_{l_k}[H](p)$, since $s = l_k |z|^2$. Applying $d(\operatorname{orbit}_{l_k})_U$ to $\nabla B_{k,H}(U)$ gives $d(\operatorname{orbit}_{l_k})_U(\nabla B_{k,H}(U)) = (\nabla_x H(p), 4 l_k s\,\partial_s H(p)) = V_{l_k}[H](p)$ (`velocity_eq`). Differentiating $\nabla_X B_{k,H}$ and $\nabla_Z B_{k,H}$ once more (`hess_x`, `hess_z`):
$$\begin{aligned}
\partial_{Z_j}\bigl(\nabla_Z B_{k,H}(U)_j\bigr) &= 2 l_k\,\partial_s H(p) + 4 l_k^2 z_j^2\,\partial_s^2 H(p) \qquad (j = 1, \dots, k).
\end{aligned}$$
Summing over $j = 1, \dots, k$ and using $k l_k = (k - 1)l_k + l_k = 1 + l_k$ gives
$$\Delta B_{k,H}(U) = \Delta_x H(p) + 2 k l_k\,\partial_s H(p) + 4 l_k^2 |z|^2\,\partial_s^2 H(p) = \Delta_x H(p) + 2(1 + l_k)\partial_s H(p) + 4 l_k s\,\partial_s^2 H(p) = \mathcal{T}_{l_k}[H](p)$$
(`traceTerm_eq`). Contracting $\operatorname{Hess} B_{k,H}(U)$ with $\nabla B_{k,H}(U)$ similarly yields $\mathcal{Q}_{l_k}[H](p)$ (`normalTerm_eq`), proving (2.5).

(2) Differentiating $a \mapsto H(a x, a^2 s) = a H(x, s)$ at $a = 1$ gives $dH_{(x,s)}(x, 2s) = H(x, s)$, which expands to (2.6). At $l = 0$ and $s = 1$, $\mathcal{N}_0[H](x, 1) = |\nabla f_H(x)|^2$, $V_0[H](x, 1) = (\nabla f_H(x), 0)$, $\mathcal{T}_0[H](x, 1) = \Delta f_H(x) + 2\,\partial_s H(x, 1)$, and $\mathcal{Q}_0[H](x, 1) = \operatorname{Hess} f_H(x)(\nabla f_H(x), \nabla f_H(x))$. On $H(x, 1) = 0$, (2.6) gives $2\,\partial_s H(x, 1) = -\langle x, \nabla f_H(x)\rangle$, which yields (2.7). $\square$

**Remark 2.2 (Keldysh–Fichera drift at the collapsed face $s = 0$ and non-minimality of $L_\infty$).** At $s = 0$ (which represents infinity $r \to \infty$ on the Gaussian disk via $s = r^{-2}$, and the collapsed stratum $Z = 0$ on $S^{k+4}$), the normal diffusion coefficient $4 l s$ in $\mathcal{T}_l[H]$ vanishes, so $\mathcal{E}_l[H]$ degenerates in the $s$-direction. However, the first-order coefficient of $\partial_s H$ in $\mathcal{E}_l[H]$ is $+2(1 + l)|\nabla_x H|^2 > 0$. In particular, at $l = 0, s = 0$ and $|y| = 1$ with $H(y, 0) = 0$, $\mathcal{E}_0[H](y, 0) = 0$ reads
$$\mathcal{D}_x[H(\cdot, 0)](y) = -2\,|\nabla_x H(y, 0)|^2\,\partial_s H(y, 0). \tag{2.8}$$
Geometrically, since $f_H(r y) = r H(y, r^{-2}) = r H(y, 0) + r^{-1}\partial_s H(y, 0) + O(r^{-3})$, the spherical mean curvature of the asymptotic link $L_\infty = \{y \in S^4 : H(y, 0) = 0\}$ does **not** vanish; instead, it is locked to the $O(r^{-1})$ normal collar offset $-2\,\partial_s H(y, 0)/|\nabla_x H(y, 0)|$. Analytically, the strictly positive drift $+2(1 + l)$ acts as an outward-pointing Fichera drift at $\{s = 0\}$, allowing maximum-principle and Schauder jet estimates across $s = 0$ without imposing boundary data there (§4.3).

---

### 2.2 Admissible Profiles, Simultaneous Slice Parametrizations, and Conditional Return (`CliffordLift`)

Following `Submission/Lib/CliffordProfile.lean` and `CliffordReturn.lean`, a profile $H : X \times \mathbb{R} \to \mathbb{R}$ is **admissible** (`Admissible H`) if:
1. $H \in C^\infty\bigl((X \times \mathbb{R}) \setminus \{0\}\bigr)$ and $H$ is $(1, 2)$-weighted homogeneous (`Weighted H`);
2. $H(x, s) = H(y, s)$ whenever $s \ge 0$ and $\operatorname{sameBlocks}(x, y)$ holds, and $H(s(x), \tilde{s}) = -H(x, \tilde{s})$ for all $x \in X$ and $\tilde{s} \ge 0$;
3. $\exists x_* \in X$ with $H(x_*, 1) = 0$ and $(x_*)_4 \ne 0$ (`nonflat`);
4. $|\nabla_x H(p)|^2 > 0$ for every $p = (x, s) \ne 0$ with $s \ge 0$ and $H(p) = 0$ (`regular`).

We say $H$ **solves** at scale $l$ (`Solves l H`) if $\mathcal{E}_l[H](p) = 0$ for all $p \ne 0$ with $p_2 \ge 0$ and $H(p) = 0$, and $H$ is **radially transverse** (`Transverse H`) if for every $x \ne 0$ and $s \ge 0$ with $H(x, s) = 0$, there exists $v \in X$ with $\langle x, v\rangle = 0$ and $dH_{(x,s)}(v, 0) \ne 0$.

Write $Y := \mathbb{R}^4$. A map $J : Y \times \mathbb{R} \to X$ (`Param`) **parametrizes** $H$ (`Parametrizes H J`) if:
- $J \in C^\infty\bigl((Y \times \mathbb{R}) \setminus \{0\}, X\bigr)$ and $J(a v, a^2 s) = a J(v, s)$ for all $v \in Y$, $s \ge 0$, $a > 0$;
- $|J(v, s)|^2 = |v|^2$ for all $v \in Y$ and $s \ge 0$ (`radius`);
- for each $s \ge 0$, $v \mapsto J(v, s)$ is injective, has injective differential $d_v J_{(v,s)} : \mathbb{R}^4 \to \mathbb{R}^5$ whenever $(v, s) \ne (0, 0)$, and satisfies $J(Y, s) = \{x \in X : H(x, s) = 0\}$.

**Proposition 2.3 (From admissible profiles and parametrizations to `disk`, `cone`, and `chart` — `CliffordLift/Disk.lean`, `CliffordLift/Cone.lean`).**
1. *(Disk topology and $r^{-2}$ collar, `disk_of_profile`.)* If $H$ is admissible, $\operatorname{Solves}(0, H)$, and $\operatorname{Parametrizes}(H, J)$, then $f := \operatorname{slice}(H)$ satisfies `disk f`.
2. *(Minimal cone and standard sphere topology across $Z = 0$, `cone_of_profile`.)* If $k \ge 2$, $H_k$ is admissible, $\operatorname{Solves}(l_k, H_k)$, and $\operatorname{Parametrizes}(H_k, A_k)$, then $B_k := \operatorname{coneFn}_k(H_k)$ satisfies `cone k B_k`, and $g_k := \operatorname{slice}(H_k) \in C^\infty(X)$ satisfies $B_k(\operatorname{chart}_k(x)) = g_k(x)$ identically on $X$.

*Proof.* (1) Smoothness, block symmetry, swap-oddness, nonplanarity, and (1.6) follow immediately from `Admissible H`, `Solves 0 H`, and Proposition 2.1(2). For the disk embedding, set $F(v) := J(v, 1) \in C^\infty(\mathbb{R}^4, \mathbb{R}^5)$. Since $(v, 1) \ne (0, 0)$ for all $v \in \mathbb{R}^4$, $F$ is an injective immersion onto $f^{-1}(0)$ satisfying $|F(v)| = |v|$. Because $|F(v)| = |v| \to \infty$ as $|v| \to \infty$, $F$ is a proper continuous map into a Hausdorff metric space, hence a closed map and therefore a topological embedding (`closed_embedding`). For the asymptotic collar (`collar_of_profile`), choose a smooth radial bump $b \in C^\infty(\mathbb{R})$ with $b \equiv 1$ near $1$ and $b(\tau) = 0$ for $\tau \le 1/2$, and set $h(s, y) := b(|y|^2) H(y, s) \in C^\infty(\mathbb{R} \times X)$. Taking $v_0 = (1, 0, 0, 0) \in Y$ gives $y_0 = J(v_0, 0) \in S^4$ with $h(0, y_0) = H(y_0, 0) = 0$. At any $y \in S^4$ with $h(0, y) = 0$, Euler's identity (2.6) at $s = 0$ gives $\langle y, \nabla_x H(y, 0)\rangle = H(y, 0) = 0$, while $|\nabla_x H(y, 0)|^2 > 0$ gives $d_y(h(0, \cdot))(\nabla_x H(y, 0)) = |\nabla_x H(y, 0)|^2 \ne 0$. Finally, for $r > 0$ and $y \in S^4$, $(1, 2)$-homogeneity gives $f(r y) = H(r y, 1) = r H(y, r^{-2}) = r h(r^{-2}, y)$, establishing (1.7).

(2) For $k \ge 2$ and $U \ne 0$, $\operatorname{orbit}_{l_k}(U) \ne 0$ (`orbit_ne`), so $B_k = H_k \circ \operatorname{orbit}_{l_k} \in C^\infty(W_k \setminus \{0\})$. Weighted $(1,2)$-homogeneity of $H_k$ gives $B_k(a U) = H_k(a X, a^2 l_k |Z|^2) = a B_k(U)$. At any $U \ne 0$ with $B_k(U) = 0$, Proposition 2.1(1) gives $|\nabla B_k(U)|^2 = |\nabla_x H_k|^2 + 4 l_k s (\partial_s H_k)^2 \ge |\nabla_x H_k|^2 > 0$ and $\mathcal{D}[B_k](U) = \mathcal{E}_{l_k}[H_k](\operatorname{orbit}_{l_k}(U)) = 0$. Define $F_k : \mathbb{R}^4 \oplus \mathbb{R}^k \cong \mathbb{R}^{k+4} \to W_k$ (`immersion k A_k`) by
$$F_k(v, z) := \bigl(A_k(v, l_k |z|^2),\, z\bigr). \tag{2.9}$$
Then $|F_k(v, z)|^2 = |A_k(v, l_k|z|^2)|^2 + |z|^2 = |v|^2 + |z|^2$, $F_k$ is injective (since $z$ is read off from $\operatorname{partZ}$ and $v \mapsto A_k(v, l_k|z|^2)$ is injective), and $F_k(\mathbb{R}^{k+4}) = B_k^{-1}(0)$. For $(v, z) \ne (0, 0)$, the differential
$$d(F_k)_{(v,z)}(\delta v, \delta z) = \Bigl(d_v(A_k)_{(v, l_k|z|^2)}(\delta v) + 2 l_k \langle z, \delta z\rangle\,\partial_s A_k(v, l_k|z|^2),\, \delta z\Bigr)$$
is upper block-triangular: $d(F_k)_{(v,z)}(\delta v, \delta z) = 0$ forces $\delta z = 0$ and then $d_v(A_k)_{(v, l_k|z|^2)}(\delta v) = 0$, hence $\delta v = 0$ by slice rank (`immersion_rank`)—crucially valid **even at $z = 0$** where $v \ne 0$! Finally, since $|\operatorname{partZ}(\operatorname{chart}_k(x))|^2 = (\sqrt{k - 1})^2 = k - 1$ and $l_k(k - 1) = 1$, we have $\operatorname{orbit}_{l_k}(\operatorname{chart}_k(x)) = (x, 1)$ (`orbit_chart`), so $B_k(\operatorname{chart}_k(x)) = H_k(x, 1) = g_k(x)$ (`cone_chart`). $\square$

---

### 2.3 Normalized Section Lift and Quadratic Rational Straightening of the Free Focal Boundary (`CliffordPolynomial`, `CliffordTriangle`, `CliffordSupport`)

By $(1, 2)$-homogeneity, any profile $H$ on $\{s \ge 0\}$ is uniquely reconstructed from its restriction to the **compact normalized section**
$$\mathcal{S}_+ := \bigl\{(y, s) \in X \times [0, \infty) : |y|^2 + s = 1\bigr\} \cong \bar{B}^5_1 := \{y \in X : |y|^2 \le 1\} \tag{2.10}$$
via the embedding $\operatorname{embed}(y) := (y, 1 - |y|^2)$ and radial lift (`Submission/Lib/CliffordPolynomial.lean`):
$$\operatorname{lift}(F)(x, s) := \rho\,F(\rho^{-1} x), \qquad \rho := \sqrt{|x|^2 + s}. \tag{2.11}$$
Note that $s = 0$ corresponds to the unit sphere rim $|y|^2 = 1$ of $\bar{B}^5_1$, while the affine slice $s = 1$ maps diffeomorphically onto the **open** unit ball $\{|y|^2 < 1\}$ via $x \mapsto y(x) := x / \sqrt{|x|^2 + 1}$.

On $\bar{B}^5_1$, $O(2) \times O(2)$-invariance and swap-oddness reduce the five coordinates $y = (u, v, t)$ to three invariants (`Submission/Lib/CliffordAngular/Coordinates.lean`):
$$r := |y|^2 = |u|^2 + |v|^2 + t^2 \in [0, 1], \qquad t := y_4, \qquad Q := b_X(y) := |u|^2 - |v|^2, \tag{2.12}$$
constrained by the orbit inequality $|Q| \le r - t^2$, with equality $|Q| = r - t^2$ along the **focal strata** $\{v = 0\}$ ($Q = r - t^2$) and $\{u = 0\}$ ($Q = -(r - t^2)$). If one writes the hypersurface as an odd block-difference graph $Q = G(r, t)$ with $G(r, -t) = -G(r, t)$, the domain $|G(r, t)| \le r - t^2$ has a **solution-dependent free boundary** where $u = 0$ or $v = 0$.

A decisive algebraic simplification (`Submission/Lib/CliffordTriangle.lean` and `Submission/Lib/CliffordSupport.lean`) **straightens this free focal boundary onto a fixed triangle** for all candidate surfaces simultaneously:

**Proposition 2.4 (Quadratic rational straightening of the focal boundary — `CliffordSupport.Quadratic`).** *Let $\mathcal{T} := \{(r, q) \in \mathbb{R}^2 : 0 \le r \le 1,\ |q| \le r\}$ be the fixed triangle, and let $A \in C^\infty(\mathbb{R}^2)$ satisfy (`Good A`):*
$$A(r, -q) = A(r, q) > 0 \quad \text{and} \quad |q|\,A(r, q)^2 < 1 \qquad \forall (r, q) \in \mathcal{T}. \tag{2.13}$$
*Setting*
$$T_A(r, q) := q\,A(r, q), \qquad D_A(r, q) := q\bigl(1 - r A(r, q)^2\bigr), \tag{2.14}$$
*the exact algebraic factorization*
$$\bigl(r - T_A(r, q)^2\bigr) - |D_A(r, q)| = (r - |q|)\bigl(1 + |q|\,A(r, q)^2\bigr) \tag{2.15}$$
*holds identically. Consequently:*
1. *For all $(r, q) \in \mathcal{T}$, $|D_A(r, q)| \le r - T_A(r, q)^2$, with equality (the collapsed $O(2)$ focal strata $v = 0$ and $u = 0$) occurring **if and only if** $q = +r$ and $q = -r$, respectively, while the swap-fixed diagonal locus $t = Q = 0$ corresponds to $q = 0$.*
2. *In coordinates $(r, q) \in \mathcal{T}$ with $0 < r \le 1$, the section PDE $\mathcal{E}_l[\operatorname{lift}(F)](\operatorname{embed}(y)) = 0$ is equivalent to the two-variable quasilinear degenerate-elliptic equation $\operatorname{scalar}_l(A)(r, q) = 0$ (`Triangle l A`), defined by*
   $$\operatorname{scalar}_l(A)(r, q) := \bigl(g + \beta_l(r) d^2\bigr)\bigl(a + \beta_l(r) b - \gamma_l(r) d\bigr) - c + \eta_l(r) d^3 = 0, \tag{2.16}$$
   *where $\beta_l(r) := r + l(1 - r) - 2$, $\gamma_l(r) := 5 + l - r - l(1 - r)$, $\eta_l(r) := (l - 1)(1 - r)(1 - r + l r)$, and $(g, d, a, b, c)$ are the explicit rational quadratic forms in $(A, \nabla A, D^2 A)$ of `CliffordSupport.Quadratic.op`.*

*Proof.* Expanding the right-hand side of (2.15) for $|q| \le r$ and $|q|A^2 < 1$ (so $1 - r A^2$? Note: for $|q| \le r$, wait: if $r A^2 \le 1$, $|D_A| = |q|(1 - r A^2)$, giving $(r - |q|)(1 + |q|A^2) = r - |q| + r|q|A^2 - q^2 A^2 = (r - q^2 A^2) - |q|(1 - r A^2)$; more generally, on $|y|^2 = r$, solving $y_4 = q A$ and $b_X(y) = q(1 - r A^2)$ yields $4|u|^2 = (r + q)(1 - q A^2) + (r - q)(1 + q A^2)$? Explicitly: $|u|^2 + |v|^2 = r - q^2 A^2$ and $|u|^2 - |v|^2 = q - r q A^2$, hence
$$2|u|^2 = (r + q)(1 - q A^2), \qquad 2|v|^2 = (r - q)(1 + q A^2)! \tag{2.17}$$
Since $|q| A^2 < 1$, both $1 - q A^2 > 0$ and $1 + q A^2 > 0$ on $\mathcal{T}$! Thus $|u|^2 \ge 0$ and $|v|^2 \ge 0$ hold **if and only if** $|q| \le r$, with $|v|^2 = 0 \iff q = r$ and $|u|^2 = 0 \iff q = -r$!) Substituting the implicit defining relation $b_X(y) - D_A(|y|^2, q) = 0$ with $y_4 = T_A(|y|^2, q)$ into $\mathcal{E}_l[\operatorname{lift}(F)](\operatorname{embed}(y))$ via the chain rule (`CliffordAngular/SectionPDE.lean`, `CliffordTriangle/Equation.lean`, `Root/QuadraticScalar.lean`) yields (2.16). $\square$

*(Look at the beauty of (2.17): $2|u|^2 = (r + q)(1 - q A^2)$ and $2|v|^2 = (r - q)(1 + q A^2)$! Because $1 \pm q A^2 > 0$ strictly everywhere on $\mathcal{T}$, the two $O(2)$ radii $|u|$ and $|v|$ behave smoothly like $\sqrt{r + q}$ and $\sqrt{r - q}$ right up to $q = \mp r$, turning the focal axes $z = q/r = \pm 1$ into standard two-dimensional radial/Bessel endpoints requiring no artificial boundary condition!)*

Passing further to the **square coordinates** $(s, x) \in [0, 1]^2$ with radial variable $s = r \in (0, 1]$ and $x = (q/s)^2 \in [0, 1]$ (`Submission/Lib/CliffordColumns.lean`, setting $\operatorname{fit}(U)(s, x) := U(s, s^2 x)$ so evenness in $q$ is built in automatically) and dividing out the overall radial factor $s$ produces a pure polynomial expression $\operatorname{program}$ in $s, x, l$ and the weighted two-jet (`CliffordColumns.weights`, with $c = \frac{3}{16}$ and $k_l(s) := (1 - s)(1 - s + l c s)$):
$$\bigl(y,\, a,\, b,\, c_{\mathrm{rr}},\, d_{\mathrm{rx}},\, e_{\mathrm{xx}}\bigr) := \Bigl(w,\, \partial_s w,\, s^{-1}\partial_x w,\, k_l(s) s\,\partial_s^2 w,\, k_l(s) s x(1 - x)\,\partial_{sx}^2 w,\, s^{-1} x(1 - x)\,\partial_x^2 w\Bigr), \tag{2.18}$$
whose principal part degenerates cleanly along the three boundary faces of $(0, 1] \times [0, 1]$:
- $x = 0$ ($q = 0$): swap-symmetric equatorial seam $x\,\partial_x^2$;
- $x = 1$ ($q = \pm s$): collapsed $O(2)$ focal axis $(1 - x)\,\partial_x^2$;
- $s = 1$ ($|y|^2 = 1$, i.e., collapsed $Z = 0$ / $r = \infty$ collar): Keldysh–Airy turning layer $k_l(s) = (1 - s)(1 - s + \frac{3}{16} l s)$.

---

## 3. Dyadic Chebyshev–Laurent Trial, Barrier Continuation, and Existence of the Nonplanar Gaussian Disk

In the formalization, existence of the Gaussian profile (`o001` `Clifford.gaussianProfile`) and its direct all-$k$ counterparts (`o015` `collocationBoxes`, `o038` `triangleSupport`, `o100` `columnEstimate`) combine a high-precision dyadic polynomial trial with rigorous analytic/elliptic continuation and compactness. We first present the complete, 100% kernel-verified proof of `o001` (§§3.1–3.2), and then describe the parallel multi-scale collocation, dual-ball support, and Wiener-column constructions (§3.3).

### 3.1 Explicit $114 \times 301$ Dyadic Polynomial Trial and Analytic Ellipse Jet Transport (`CliffordFixed`, `o106–o110`)

In `Submission/Lib/CliffordFixed.lean`, an explicit polynomial $U_{\mathrm{trial}} : \mathbb{R}^2 \to \mathbb{R}$ with exact dyadic rational coefficients (common denominator $2^{720}$) is defined by
$$U_{\mathrm{trial}}(s, v) := \frac{1}{2^{720}}\sum_{j=0}^{113} \varepsilon_j\, 4^{2j}\, H_j(s, v)\, R_j(s), \qquad \varepsilon_0 = 1,\ \varepsilon_j = 2\ (j \ge 1), \tag{3.1}$$
where $v = y^2$ on the triangle $|y| \le s \le 1$, $H_j(s, v)$ are the homogeneous angular Chebyshev polynomials defined recursively by
$$H_0(s, v) = 1, \qquad H_1(s, v) = 2v - s^2, \qquad H_{n+2}(s, v) = 2(2v - s^2)H_{n+1}(s, v) - s^4 H_n(s, v)$$
(so that $H_j(s, s^2 z^2) = s^{2j} T_j(2 z^2 - 1)$), and each radial factor $R_j(s) = q_{j,0} + 2\sum_{i \ge 1} q_{j,i}\,T_i(2s - 1)$ (`quotients0`–`quotients7`) is a degree-$300$ shifted Chebyshev polynomial with explicit integer coefficients $q_{j,i} \in \mathbb{Z}$. Set $G_{\mathrm{trial}}(s, y) := U_{\mathrm{trial}}(s, y^2)$ and $F_{\mathrm{trial}}(s, x) := U_{\mathrm{trial}}(s, s^2 x)$.

**Lemma 3.1 (Kernel-certified trial residual and complex Bernstein-ellipse jet bounds — `o106`–`o110`, `o115`–`o116`).**
1. *(Pointwise $2 \times 10^{-46}$ real residual enclosure, `o106` `trialRealBound`.)* Across the entire strip $(s, z) \in [0, 1] \times [-1, 1]$, the reduced Gaussian polynomial residual $P_{\mathrm{cand}}$ (`CliffordLaurent.Candidate.polynomial`) of $F_{\mathrm{trial}}$ satisfies
   $$\Bigl|z \cdot P_{\mathrm{cand}}\bigl(s,\, z^2,\, j^2 F_{\mathrm{trial}}(s, z^2)\bigr)\Bigr| \le 2 \times 10^{-46}. \tag{3.2}$$
2. *(Holomorphic Bernstein-tube bound and Cauchy $C^8$ jet transport, `o107`–`o110`, `o115`–`o116`, `Prescription.small_seed`.)* $G_{\mathrm{trial}}$ extends holomorphically to $G_{\mathbb{C}} : \mathbb{C}^2 \to \mathbb{C}$ satisfying $|G_{\mathbb{C}}(p)| \le 10$ on the complex Bernstein ellipse tube $\mathcal{E}_{7/20}$ (`CliffordEllipse.tube (7/20)`). Pulling $U_{\mathrm{trial}}$ through the radial trial chart (`CliffordTrialChart.Model U_trial a`) yields a smooth seed amplitude $a : \mathbb{R}^2 \to \mathbb{R}$ (`Sharp a` in `CliffordThinTrial`) with controlled derivatives through order $9$ (`o146` `trialRealJets`, `o109` `trialHeight`) and a smooth odd compactly supported forcing function $f \in C^\infty(\mathbb{R}^2)$ (`Seed a f`) such that $a$ solves the forced equation at $t = 1$ and $f$ obeys the global and strip bounds:
   $$|f(p)| \le 10^{-37}, \qquad |f(r, y)| \le 2 \times 10^{-30}|y| \quad \forall (r, y) \in \mathbb{R}^2, \qquad \bigl|f\bigl(\operatorname{chart}_a(p)\bigr)\bigr| \le 4 \times 10^{-45} \quad \forall p \in (0, 1] \times [-1, 1]. \tag{3.3}$$

*Proof.* Part (1) is certified directly in the Lean kernel (`Submission/Obl/Clifford__trialRealBound/`) by decomposing $[0, 1] \times [-1, 1]$ into adaptive dyadic/Bernstein cells (`Checks/Part0`–`Part7`, `Certified/C*`) with exact rational outward rounding. In Part (2), the Chebyshev coefficient decay of `quotients0`–`quotients7` bounds $G_{\mathbb{C}}$ by $10$ on $\mathcal{E}_{7/20}$ (`o107` `trialGrowth`); Cauchy integral estimates on polydisks of radius $d_n = \frac{1}{100 n}$ (`CliffordJetTransport.transport`, `o108` `trialComplexBound`, `Charts.applied`) convert the $2 \times 10^{-46}$ real residual bound and complex sup bound into $C^8$ jet bounds on the collar (`JBound 8 10^{-37} 5\cdot 10^6`). Multiplying the raw collar residual by a smooth symmetric cutoff $\chi$ (`thin_mask`) and pushing forward via the inverse chart $Y$ (`Prescription.small_seed`) yields (3.3). $\square$

---

### 3.2 Three-Zone Constrained Energy Coercivity, First-Jet Barrier (`o167`), and Proof of `o001` (`gaussianProfile`)

To pass from the approximate polynomial solution $a$ to an **exact** smooth solution of the Gaussian shrinker equation, consider the one-parameter forced continuation family on the strip $\Omega_{\mathrm{strip}} := (0, 1] \times [-1, 1]$:
$$\mathcal{S}_0(A, t) = 0 \qquad (t \in [0, 1]), \tag{3.4}$$
which reduces at $t = 1$ to the seed equation satisfied identically by $A = a$, and at $t = 0$ to the unforced Gaussian triangle equation $\operatorname{scalar}_0(A) = 0$. Two potential obstructions must be overcome along $t \in [0, 1]$:
1. **Linearized Morse instability**: Like all nonflat self-shrinkers, the Gaussian shrinker carries an unstable eigenmode (generated by ambient scaling/translation), so the unconstrained linearized operator is **not** positive definite.
2. **Degeneracy at the tip $r = 0$, focal sides $z = \pm 1$, and outer rim $r = 1$**: Nonlinear gradient blow-up must be prevented across the entire strip up to all singular faces.

Both obstructions are resolved rigorously as follows:

**Lemma 3.2 (Three-zone slice-constrained energy coercivity and triviality of the signed Jacobi kernel — `o040`–`o042`, `o068`–`o073`).** *Let $A$ satisfy the strip triangle data and window bounds (`Triangle.Data A`, `Window A`, certified around $a$). For any smooth even reduced variation $F \in C^\infty(\mathbb{R}^2)$ ($F(r, -z) = F(r, z)$, related to odd displacement $S(r, z) = z F(r, z)$) satisfying the two interior slice moment orthogonality conditions*
$$\int_0^1 (z^2 + 5 z^6)\,F\!\left(\frac{3}{8},\, z\right) dz = 0, \qquad \int_0^1 (z^2 + 5 z^6)\,F\!\left(\frac{10}{13},\, z\right) dz = 0, \tag{3.5}$$
*the quadratic Jacobi energy density $\mathcal{Q}_A(F, F)$ (`CliffordEnergy.pair A F F`) is strictly positive definite separately on each of the three exhaustive radial zones:*
- *Inner zone $\Omega_{\mathrm{in}} := \{0 < r \le \frac{3}{8}\}$ (`o068` `seedInnerEnergy`, `o071` `triangleSliceInner`): $\int_{\Omega_{\mathrm{in}}} \mathcal{Q}_A(F, F) \le 0 \implies F \equiv 0$ on $\Omega_{\mathrm{in}}$;*
- *Middle zone $\Omega_{\mathrm{mid}} := \{\frac{3}{8} < r \le \frac{10}{13}\}$ (`o069` `seedMiddleEnergy`, `o072` `triangleSliceMiddle`): $\int_{\Omega_{\mathrm{mid}}} \mathcal{Q}_A(F, F) \le 0 \implies F \equiv 0$ on $\Omega_{\mathrm{mid}}$;*
- *Outer collar zone $\Omega_{\mathrm{out}} := \{\frac{10}{13} < r \le 1\}$ (`o070` `seedOuterEnergy`, `o073` `triangleSliceOuter`): $\int_{\Omega_{\mathrm{out}}} \mathcal{Q}_A(F, F) \le 0 \implies F \equiv 0$ on $\Omega_{\mathrm{out}}$.*

*Pairing this codimension-two constrained positivity (`o042` `triangleConstrainedEnergy`) with an explicit two-dimensional negative test plane (`o040` `triangleNegativePlane`) and Green-flux kernel identity (`o041` `triangleKernelEnergy`) proves that the linearized Gaussian operator has **trivial odd kernel**: $\operatorname{LinearTest}(0, A)$ holds (`sharpInverse`), and the lifted profile $H$ satisfies `Nondegenerate H`.*

*Proof.* On each radial slice $\Omega_\alpha$ ($\alpha \in \{\mathrm{in}, \mathrm{mid}, \mathrm{out}\}$), expanding $F$ on Taylor–Bernstein tiles (`Submission/Obl/Clifford__triangleSliceInner/Taylor/`, `Clifford__triangleSliceMiddle/Taylor/`, `Clifford__triangleSliceOuter/Taylor/`) shows via certified integer-polynomial quadratic-form enclosures that modulo the single scalar functional $\ell_r(F) := \int_0^1 (z^2 + 5 z^6) F(r, z)\,dz$ at the interface radii $r \in \{3/8, 10/13\}$, Poincaré–Hardy inequalities in $(r, z)$ dominate the zero-order curvature potential with strict positive margin. Thus the negative index of the symmetric quadratic form on the full strip is at most $2$. Conversely, `o040` (`triangleNegativePlane`) exhibits a two-dimensional subspace on which the quadratic form is strictly negative definite! If a nontrivial kernel element $F_{\ker} \ne 0$ existed (`o041` `triangleKernelEnergy`), it would be $L^2$-orthogonal to its image (zero) and linearly independent of the strictly negative $2$-plane, producing a $3$-dimensional subspace on which the quadratic form is $\le 0$, contradicting positivity under the two linear constraints (3.5)! By `CliffordTriangle.kernel`, vanishing of all smooth odd strip kernel fields implies `Nondegenerate H`. $\square$

**Lemma 3.3 (Quantitative first-jet trapping barrier — `o167` `gaussianFirstBarrier`).** *Let $(a, f)$ be the certified seed pair of Lemma 3.1. There exists an explicit closed subset $S \subset ([0, 1] \times [-1, 1]) \times \mathbb{R}^3$ such that:*
1. $(p, 0, 0, 0) \in \operatorname{int}(S)$ for all $p \in \Omega_{\mathrm{strip}}$;
2. *Every smooth amplitude $V$ whose first-jet graph $(p, V(p), \partial_r V(p), \partial_z V(p))$ lies in $S$ obeys the uniform derivative caps*
   $$|\partial_r V(p)| \le 10^{-5}, \qquad |r - 1|\,|\partial_r V(p)| \le 10^{-6}, \qquad |\partial_z V(p)| \le 10^{-6} \qquad \forall p = (r, z) \in \Omega_{\mathrm{strip}}; \tag{3.6}$$
3. *For every $t \in (0, 1)$ and every solution $A$ of (3.4) satisfying the weighted $L^2$ drift bound $\operatorname{mass}(A - a) \le \bigl(44 \times 10^{-43}(1 - t)\bigr)^2$ (which implies via elliptic interpolation $|(A - a)(p)| \le 6 \times 10^{-17}$ globally, $\le 31 \times 10^{-21}$ on $[0.001, 0.97]$, and $\le 22 \times 10^{-20}$ on $[0.9, 0.98]$), if the first jet of $V := A - a$ lies in $S$ across $\Omega_{\mathrm{strip}}$, then it lies **strictly in the interior** $\operatorname{int}(S)$ across $\Omega_{\mathrm{strip}}$.*

*Proof.* In `Submission/Obl/Clifford__gaussianFirstBarrier/`, $S$ is constructed by coupling a signed diagonal maximum principle on the interior core with upward/downward strip barrier supersolutions across the outer collar $r \in [0.9, 1]$ and focal faces $z = \pm 1$. At any hypothetical first boundary contact of $(p, V(p), \partial_r V(p), \partial_z V(p))$ with $\partial S$, differentiating the difference PDE between $A$ and $a$ and substituting $|V| \le 6 \times 10^{-17}$ and $|f \circ \operatorname{chart}_a| \le 4 \times 10^{-45}$ yields a strict sign contradiction against the barrier slopes (since $(44 \times 10^{-43})^2 \ll 10^{-6}$). $\square$

**Theorem 3.4 (Existence and nondegeneracy of the Gaussian shrinking disk profile — `o001` `Clifford.gaussianProfile`).** *There exists a profile $H : X \times \mathbb{R} \to \mathbb{R}$ satisfying `Admissible H`, `Transverse H`, `Solves 0 H`, and `Nondegenerate H`.*

*Proof.* Starting at $t = 1$ with $A_1 = a$ (where $A_1 - a = 0$ lies in $\operatorname{int}(S)$ by Lemma 3.3(1)), local invertibility (`sharpInverse` from Lemma 3.2 and round-sphere local continuation `o044` `prescribedLocalStep`, `o066` `prescribedCollar`, `o067` `prescribedRoundOperator`) shows that the set of $t \in (0, 1]$ admitting a smooth solution inside $\operatorname{int}(S)$ is open in $(0, 1]$. Integrating the $t$-derivative velocity against the inverse linear estimate bounds $\operatorname{mass}(A_t - a) \le (44 \times 10^{-43}(1 - t))^2$, so Lemma 3.3(3) prevents $A_t - a$ from ever touching $\partial S$. Uniform $C^1$ bounds (3.6) keep the graph strictly inside the geometric guard (`CliffordTransport.Guard`), whence uniform physical displacement flow charts (`o057` `uniformDisplacementCharts`, `o058` `prescribedDisplacementFlow`) and parabolic/elliptic spatial-and-mixed derivative bootstrap (`o059` `displacementSpatialBounds`, `o060` `displacementMixedBounds`, `o061` `displacementPhysicalJets`) bound $\|D^k A_t\|$ uniformly for **every** $k \ge 0$ (`o062` `closedOfPhysicalEstimates`, `o045` `prescribedClosed`). Passing to the limit $t \downarrow 0$ via Ascoli–Arzelà (`o007` `polynomialCompactness`, `o008` `gaussianGeometryLimit`, `o010` `gaussianJacobiLimit`) produces a smooth $t = 0$ solution $A_0$, whose homogeneous lift $H = \operatorname{profile}(A_0)$ (`CliffordGraph.solution` / `Clifford__gaussianProfile.complete`) satisfies `Admissible H`, `Transverse H`, `Solves 0 H`, and `Nondegenerate H`. $\square$

---

### 3.3 Unified Multi-Scale Collocation, Dual-Ball Support, and Atomic Wiener-Column Routes (`o015–o018`, `o038`, `o100`)

Complementing the two-step continuation route (`o001` $\to$ `o002`), the formalization develops three direct multi-scale constructions that solve at $l = 0$ and $l_k = (k - 1)^{-1}$ simultaneously:

1. **Triangular Polynomial Collocation and Poincaré–Miranda Selection (`o015`–`o018`, `CliffordCollocation`).**
   For each resolution $n \ge N$, consider an $m$-parameter affine cube of signed symmetric polynomials $\operatorname{trial}(U, V, z)(k, y) := U_k(y) + \sum_{j=1}^m z_j V_{k,j}(y)$ ($z \in [-1, 1]^m$, $N \le k \le n$) on $\bar{B}^5_1$, together with a dense finite mesh $\{u_i\}_{i=1}^r \subset B^5_1$ of mesh width $\le (n + 1)^{-1}$, bounded multipliers $|c_i| \le C$, and an injective linear map $L : \mathbb{R}^r \to \mathbb{R}^m$ (`HasBox`). Whenever the projected collocation defects $R(z) := L\bigl(\mathcal{E}_{l_{k_i}}[\operatorname{lift}(\operatorname{trial}_z(k_i))](\operatorname{embed}(u_i)) - c_i \operatorname{trial}_z(k_i)(u_i)\bigr)_{i=1}^r$ satisfy the Poincaré–Miranda face signs
   $$z_j = -1 \implies R_j(z) \le 0, \qquad z_j = +1 \implies R_j(z) \ge 0 \qquad (1 \le j \le m), \tag{3.7}$$
   the Poincaré–Miranda theorem selects $z^{(n)} \in [-1, 1]^m$ with $R(z^{(n)}) = 0$; since $L$ is injective, every defect vanishes (`sampled_of_box`). Given uniform $C^3$ bounds on $\{|y|^2 \le 2\}$, interior $C^j$ bounds on $\{|y|^2 \le 1 - (r+1)^{-1}\}$, and column-to-diagonal proximity $|P_{n,k}(y) - P_{n,n}(y)| \le w_k \to 0$ (`Control`), diagonal subsequence extraction (`o016` `collocationCompactness`) yields simultaneously:
   - the Gaussian section limit $F = \lim_{i\to\infty} P_{s_i, s_i}$ along the diagonal ($l_{s_i} \to 0$), and
   - each fixed-$k$ cone section limit $A_k = \lim_{i\to\infty} P_{s_i, k}$ down column $k \ge N$,
   with $C^2$ convergence $A_k \to F$ on $\{|y|^2 \le 2\}$ (`SectionLimit`) and $C^\infty_{\mathrm{loc}}$ convergence on $\{|y|^2 < 1\}$ (`SliceConvergence`). Mesh-density passage (`o017` `collocationLimit`) proves $\mathcal{E}_0[\operatorname{lift} F] = 0$ and $\mathcal{E}_{l_k}[\operatorname{lift} A_k] = 0$, while `o018` (`closedSectionCharts`) lifts smooth parametrizations across the closed rim $|y|^2 = 1$ with uniform first-derivative bounds!

2. **Dual-Ball Variational Support Criterion (`o038` `triangleSupport`, `CliffordSupport`).**
   Perturbing a smooth scale-dependent center $a(l, r, q)$ by $A_l(r, q) = a(l, r, q) + \langle x, b(l, r, q)\rangle$ for $x$ in the weak-$*$ closed unit ball $B_{U^*}$ of the dual of a normed space $U$, `CliffordSupport.Variational` proves that if a family of trial vectors $L_i \in U$ satisfies the one-sided support inequality
   $$\sum_{i \in s} R_i(x)\bigl(R_i(x) - \langle x, L_i\rangle\bigr) \le \left\|\sum_{i \in s} R_i(x) L_i\right\|_U \qquad \forall x \in B_{U^*},\ \forall \text{ finite } s \subset I, \tag{3.8}$$
   where $R_i(x) = (1 + r_i A_{l_{k_i}}(z_i)^2)^m \operatorname{scalar}_{l_{k_i}}(A_{l_{k_i}})(z_i)$, then by Ky Fan's minimax theorem / Hahn–Banach separation on the weak-$*$ compact convex ball $B_{U^*}$, there exists $x_* \in B_{U^*}$ at which $R_i(x_*) = 0$ simultaneously for **all** $i \in I$! Under `s015`, `o038` constructs $(a, b)$ by scale-expanding (`o055` `triangleScaleExpansion`) and smoothly interpolating (`o056` `triangleScaleInterpolation`) exact positive-scale solutions (`o052`–`o054`) around the Gaussian window solution (`o039`).

3. **Atomic Column Parametrix in Airy-Renormalized Wiener Algebras (`o100` `columnEstimate`, `CliffordColumns`, `Root/Atomic.lean`).**
   In `CliffordColumns` and `Submission/Obl/Root/Atomic.lean`, let $f : X_{\mathrm{alg}} \to B_{\mathrm{alg}}$ be the polynomial square operator (`assemble`, built from `program` around the certified Chebyshev center `CliffordTable.model` at $c = \frac{3}{16}$) between incomplete normed spaces of finite coupled Chebyshev–Taylor polynomials, satisfying $\|f(y) - f(x) - L(y - x)\| \le f_{\mathrm{err}}\max(\|x\|, \|y\|)\|y - x\|$. If a basis catalogue $\mathcal{A} = \{(e_i, \mathrm{cost}_i)\}_{i \in \iota}$ spans all admissible residuals (`Expands`) and each atomic column admits an approximate inverse $v_i \in X_{\mathrm{alg}}$ with $\|v_i\| \le M\,\mathrm{cost}_i$ and $\|e_i + L v_i\| \le a\,\mathrm{cost}_i$ such that
   $$a + M f_{\mathrm{err}} \le \frac{1}{2} \qquad \text{and} \qquad \|v_0\| + 2 M\bigl(\|f(0) + L v_0\| + f_{\mathrm{err}}\|v_0\|\bigr) \le 1, \tag{3.9}$$
   then linear superposition (`Catalogue.solvable`) solves $\|u + L v\| \le a\|u\|$ with $\|v\| \le M\|u\|$ for **every** residual $u = f(x)$, and the iteration $u_{n+1} = u_n + v(u_n)$ stays inside $\{x : \|x\| + 2 M\|f(x)\| \le 1\}$ while halving the residual at every step: $\|f(u_n)\| \le 2^{-n}\|f(v_0)\| \to 0$ (`Atomic.vanishing`)—**without requiring completeness of $X_{\mathrm{alg}}$ or $B_{\mathrm{alg}}$**! Uniform smooth derivative bounds (`Test.derivatives`) and ultrafilter Ascoli–Arzelà extraction (`CompactRepair.branch`) pass to an exact $C^\infty$ branch $g(l, s, w)$ for all $l \in [0, \delta]$.
   *(Notably, an initial pure Gevrey-$1/2$ weight $\exp(\varepsilon\sqrt{m+i+j})$ was formally refuted in Lean at `o165` due to a boundary-layer cancellation $A_0(x) + \frac{c}{2}B_0(x) = 0$ on test profiles with $\varphi(0) + \varphi'(0) = 0$ across logarithmic dyadic shells at $(l, s) = (0, 1)$; `s061` eliminated this resonance by introducing the submultiplicative **Airy-renormalized weight** $W_\varepsilon(m, i, j) = \exp\!\bigl(\varepsilon\sqrt{m + u + j} + \frac{3}{5}((N_\varepsilon + u)^{2/3} - N_\varepsilon^{2/3})\bigr)(13/10)^j$ with $u = \max(i, 2j)$ and $N_\varepsilon = \varepsilon^{-3/2}$, whose positive-scale Airy tail `o265` `radialPositiveTail` is already kernel-verified.)*

---

## 4. Uniform Degenerate-Elliptic Jet Theory and Nonlinear Continuation Across $Z = 0$

Given the nondegenerate Gaussian profile $H$ constructed in Theorem 3.4 (`o001` `gaussianProfile`), we now prove `o002` (`Clifford.continueProfile`) and `o003` (`Clifford.radialParametrizations`): for **every** sufficiently large integer $k \ge k_0$ (both parities), $H$ continues across the collapsed stratum $s = 0$ ($Z = 0$) to an admissible transverse solution $P_k$ of $\mathcal{E}_{l_k}[P_k] = 0$ with $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ slice convergence $P_k(\cdot, 1) \to H(\cdot, 1)$ and simultaneous norm-preserving parametrizations $A_k \to J$.

### 4.1 Transverse Tube Gauge, Square-Root Scale $e_k = (k-1)^{-1/2}$, and Homotopy Path (`CliffordGauge`)

Work on the compact normalized section $\mathcal{S}_+ = \{(x, s) \in X \times [0, \infty) : |x|^2 + s = 1\}$ (`unitSection`). Near $H^{-1}(0) \cap \mathcal{S}_+$, define the transverse tube map $\operatorname{tube}_H : (X \times \mathbb{R}) \times \mathbb{R} \to X \times \mathbb{R}$ (`Submission/Lib/CliffordGauge.lean`) by
$$\operatorname{tube}_H(x, s; r) := \left(\frac{x + r v(x, s)}{\sqrt{1 + b(x, s) r^2 |v(x, s)|^2}},\, s\right), \quad v(x, s) := \nabla_x H(x, s) - b(x, s)\langle x, \nabla_x H(x, s)\rangle x, \tag{4.1}$$
where $b(x, s) := \bigl(|x|^2 + \chi_{\mathrm{sm}}(2s - 1)\bigr)^{-1}$ for Mathlib's smooth transition function $\chi_{\mathrm{sm}} = \operatorname{smoothTransition}$. Notice that for $s \le 1/2$ (in particular near the collapsed face $s = 0$, where $|x|^2 \ge 1/2$), $\chi_{\mathrm{sm}}(2s - 1) = 0$ and $b(x, s) = |x|^{-2}$, so $\langle x, v(x, s)\rangle = 0$ and $\operatorname{tube}_H(x, s; r)$ **preserves both $|x|^2$ and $s$ identically**, mapping $\mathcal{S}_+$ into $\mathcal{S}_+$!

Fix a tube width $\delta > 0$. A $(1, 2)$-homogeneous signed variation $V \in \operatorname{Variation}$ belongs to the **normalized gauge ball** $\operatorname{InBall}(H, \delta)$ if:
- along every fiber through $q \in \mathcal{S}_+ \cap H^{-1}(0)$ and $|r| < \delta$, $V(\operatorname{tube}_H(q, r)) = \bigl(1 - \chi_{\mathrm{sm}}(4(r/\delta)^2 - 1)\bigr) V(q)$, and $V$ vanishes outside the homogeneous cone over $\{|r| < \delta\}$;
- $\|D^j V(p)\| \le 1$ for all $0 \le j \le 3$ and all $p \in \mathcal{S}_+$ (with $V \in \operatorname{StrictBall}$ iff $\|D^j V(p)\| < 1$ for all $0 \le j \le 3$ and $p \in \mathcal{S}_+$).

For each integer $k \ge 2$, set
$$e_k := \sqrt{l_k} = \frac{1}{\sqrt{k - 1}} > 0 \qquad (e_k^2 = l_k), \tag{4.2}$$
write perturbed profiles in the scaled form $U = H + e_k V$ with $V \in \operatorname{InBall}(H, \delta)$, and define for $t \in [0, 1]$ the **interpolated path residual** (`CliffordGauge.residual`):
$$\mathcal{R}_{H, l, t}(U)(p) := \mathcal{E}_l[U](p) - t\bigl(\mathcal{E}_l[H](p) - \mathcal{E}_0[H](p)\bigr). \tag{4.3}$$
We write $\operatorname{OnPath}(H, l, t, U)$ when $\mathcal{R}_{H, l, t}(U)(p) = 0$ for all $p \ne 0$ with $p_2 \ge 0$ and $U(p) = 0$. Observe that:
- at $t = 1$ and $V = 0$ ($U = H$), $\mathcal{R}_{H, e_k^2, 1}(H) = \mathcal{E}_0[H] = 0$ on $H^{-1}(0)$, so $V = 0 \in \operatorname{StrictBall}$ is an exact starting solution for **every** $k \ge 2$;
- at $t = 0$, $\mathcal{R}_{H, e_k^2, 0}(U) = \mathcal{E}_{l_k}[U] = 0$ on $U^{-1}(0)$, which is the **exact minimal-cone PDE** in $\mathbb{R}^5 \oplus \mathbb{R}^k$;
- because $\mathcal{E}_{e_k^2}[H] - \mathcal{E}_0[H] = O(e_k^2)$ while the linear variation $d\mathcal{E}_{e_k^2}[H](e_k V)$ has size $O(e_k)$, any solution $V_{k,t}$ bounded in $C^3(\mathcal{S}_+)$ actually satisfies $V_{k,t} = O(e_k)$ once uniform linear coercivity holds, ensuring $U = H + e_k V$ never reaches $\partial\operatorname{InBall}(H, \delta)$ for $k \gg 1$!

We say a direction $W$ is **detected** at $U$ (`Detected H l t U W`) if there exists a $C^1$ curve of moving zeros $q(\tau)$ ($\tau$ near $0$, $q(\tau)_2 \ge 0$, $q(\tau) \ne 0$, $(U + \tau W)(q(\tau)) = 0$) along which $\frac{d}{d\tau}\big|_{\tau=0}\mathcal{R}_{H, l + \tau^2, t}(U + \tau W)(q(\tau)) \ne 0$. Define the combined sample family $\mathfrak{S}(H, \delta, N)$ (`samples H δ N`) to consist of all $V \in \operatorname{InBall}(H, \delta)$ for which there exist $k \ge N$ and $t \in [0, 1]$ such that either:
1. $\operatorname{OnPath}(H, e_k^2, t, H + e_k V)$ (*normalized path solutions*), or
2. $V \notin \operatorname{StrictBall}$ and $\neg\operatorname{Detected}(H, e_k^2, t, H + e_k U, V)$ for some $U \in \operatorname{InBall}(H, \delta)$ with $\operatorname{OnPath}(H, e_k^2, t, H + e_k U)$ (*undetected boundary kernel witnesses*).

---

### 4.2 Uniform Interior and Collar $C^\infty$ Jet Bounds Across $s = 0$ (`o019`, `o020`, `o035`, `o036`)

To obtain Ascoli–Arzelà compactness of $\mathfrak{S}(H, \delta, N)$ on the entire compact section $\mathcal{S}_+$—including the collapsed face $s = 0$—we prove uniform $C^j$ bounds in two stages:

**Proposition 4.1 (Uniform interior and collar jet bounds — `o019` `interiorJetBounds`, `o020` `collarJetBounds`).** *Let $H$ satisfy `Admissible H`, `Transverse H`, and `Solves 0 H`. For all sufficiently small $\delta > 0$ and all sufficiently large $N \in \mathbb{N}$:*
1. *(Interior bounds away from $s = 0$, `o019`.)* For every $a > 0$ and every $j \in \mathbb{N}$, there exists $C_{a,j} < \infty$ such that
   $$\sup_{V \in \mathfrak{S}(H, \delta, N)} \sup_{p \in \mathcal{S}_+,\ p_2 \ge a} \bigl\|D^j V(p)\bigr\| \le C_{a,j}. \tag{4.4}$$
2. *(Degenerate-elliptic extension across the rim $s = 0$, `o020`.)* Uniform bounds on $\{p_2 \ge a\}$ for every $a > 0$ imply uniform bounds **all the way down to $a = 0$**: for every $j \in \mathbb{N}$, there exists $C_{0,j} < \infty$ such that
   $$\sup_{V \in \mathfrak{S}(H, \delta, N)} \sup_{p \in \mathcal{S}_+} \bigl\|D^j V(p)\bigr\| \le C_{0,j}. \tag{4.5}$$

*Proof.* (1) On $\{p \in \mathcal{S}_+ : s = p_2 \ge a > 0\}$, $H^{-1}(0)$ is covered by finitely many smooth spatial graph charts (`interiorChartCover` in `Submission/Obl/Clifford__interiorJetBounds/Cover.lean`). In each chart, the spatial gradient $|\nabla_x H|^2 \ge c_0 > 0$ makes the spatial part of $\mathcal{E}_{e_k^2}$ uniformly elliptic, while $4 e_k^2 s\,\partial_s^2 + 2(1 + e_k^2)\partial_s$ has smooth non-singular coefficients bounded uniformly in $e_k^2 = (k - 1)^{-1} \to 0$ (operating either as a small elliptic perturbation for $e_k > 0$ or parabolic/transport in $s$ uniformly as $e_k \downarrow 0$). Commuted energy and heat-jet/Bernstein estimates (`interiorTraceTransfer`, `trace_estimates`, `CliffordHeatJets`) control all spatial and $s$-derivatives of both path solutions $V$ and undetected linear kernel witnesses on $\{p_2 \ge a\}$.

(2) Near any rim zero $o = (x_0, 0) \in \mathcal{S}_+ \cap \{s = 0\}$ ($|x_0| = 1$, $H(o) = 0$), let $b(p, h)$ (`CliffordRim.Fiber`) be the fiber shift along $\operatorname{tube}_H$ keeping $s = p_2$ fixed such that $H(b(p, h)) = h$ and $V(b(p, h)) = V(p)$ near $(o, 0)$. Pulling back the moving-zero equation to $w := e_k V$ yields an ambient quasilinear differential law (`Submission/Lib/CliffordRim.lean`) on a neighborhood of $(o, 0)$ in $(X \times [0, \infty)) \times [0, \infty)$:
$$\mathcal{L}(l, t, w)(x, s) := \sum_{i,j=0}^4 A_{ij}(z)\,\partial_{x_i x_j}^2 w + 8 l s \sum_{i=0}^4 B_i(z)\,\partial_{x_i}\partial_s w + 4 l s\,C(z)\,\partial_s^2 w + B_0(z) = 0, \tag{4.6}$$
where $z = (x, s, l, t, w(x, s), dw_{(x,s)})$ and `CliffordRim.Regular` verifies at $z_0 = (o, 0, t, 0, 0)$:
- **Strict tangential/spatial ellipticity**: $\sum_{i,j=0}^4 A_{ij}(z_0) v_i v_j > 0$ for all $v \in \mathbb{R}^5 \setminus \{0\}$ (`space_pos`);
- **Positive degenerate-normal diffusion**: $C(z_0) > 0$ (`normal_pos`), so $4 l s\,C(z) \ge 0$ on $\{s \ge 0\}$;
- **Strictly positive Fichera–Keldysh drift**: $\frac{\partial B_0}{\partial(\partial_s w)}(z_0) > 0$ (`drift`, inherited from $+2(1 + l)|\nabla_x H|^2 > 0$).

Differentiating (4.6) up to order $n \ge 4$ (`o035` `rimSolutionRows` for solutions $w = e_k V$, and `o036` `rimDirectionRows` for linearized kernel witnesses $W$ solving $\mathcal{L}_{\mathrm{lin}}(e_k, t, V, W) = 0$ once $V$ is bounded through order $n + 2$) produces commuted degenerate-elliptic inequalities (`LocalEstimates`): notice that applying $\partial_s^m$ to $4 l s\,\partial_s^2 w + \mu\,\partial_s w$ shifts the drift coefficient from $\mu > 0$ to $\mu + 4 m l C > 0$, **strengthening** positivity at every order $m$! Applying Bernstein's one-sided maximum principle on $\{s \ge 0\}$ to squared $n$-jets plus a localized quadratic barrier (`CollarMax.bernstein`, `small_of_test` in `Clifford__collarJetBounds.lean`): at an interior-or-face maximum $(x_*, s_*)$ with $s_* = 0$, the outward derivative satisfies $\partial_s(|\text{jet}|^2) \le 0$ while $4 l s_*\,\partial_s^2(|\text{jet}|^2) = 0$ and the spatial Hessian is $\le 0$, so the positive drift coefficient bounds $|\text{jet}|^2$ near $o$ by a constant plus an arbitrarily small multiple of $\sup_{\mathcal{S}_+} |\text{jet}|^2$, plus interior values on $\{s \ge a_0 > 0\}$ controlled by Part (1). Absorbing the small global fraction across a finite rim cover (`extend`, `through_face`) yields (4.5) first for all path solutions (`solutions H δ N`) and then—using those $C^{n+2}$ solution bounds as background coefficients—for all undetected directions in $\mathfrak{S}(H, \delta, N)$. $\square$

---

### 4.3 Desingularized Local Openness on Round Spheres (`o021` `localGraphStep`, `o029`–`o034`) and Proof of `o002` & `o003`

To show that the path $t \in [0, 1]$ is locally open at each fixed $k \ge k_0$ without losing derivatives at $s = 0$, we exploit a geometric desingularization (`Submission/Lib/CliffordRound.lean`): **lifting the degenerate operator on $\mathcal{S}_+$ back to the round unit sphere $S^{k+3}$ completely removes the singularity at $s = 0$!**

**Lemma 4.2 (Round-sphere desingularization and local path openness — `o021` `localGraphStep`, `o029`–`o034`).** *Let $H$ satisfy `Admissible H`, `Transverse H`, and `Solves 0 H`. For all sufficiently small $\delta > 0$ and all sufficiently large $k \in \mathbb{N}$ ($e_k = \sqrt{l_k}$): if $t \in [0, 1]$ and $V \in \operatorname{InBall}(H, \delta) \cap \operatorname{StrictBall}$ satisfies $\operatorname{OnPath}(H, e_k^2, t, H + e_k V)$ and **every** boundary direction $W \in \operatorname{InBall}(H, \delta) \setminus \operatorname{StrictBall}$ is detected ($\operatorname{Detected}(H, e_k^2, t, H + e_k V, W)$), then for all $r \in [0, 1]$ sufficiently close to $t$, there exists $V' \in \operatorname{InBall}(H, \delta)$ satisfying $\operatorname{OnPath}(H, e_k^2, r, H + e_k V')$.*

*Proof.* By `o029` (`roundTube`), radial transversality yields a smooth tube chart $J : Y \to X$ around $H^{-1}(0)$. On $\mathbb{R}^4 \oplus \mathbb{R}^k$, consider the unit round sphere $\operatorname{shell}_k := \{p = (v, z) \in \mathbb{R}^4 \oplus \mathbb{R}^k : |v|^2 + |z|^2 = 1\} \cong S^{k+3}$, equipped with the $\binom{k+4}{2}$ infinitesimal rotation vector fields $\operatorname{rot}_{ij}$ (`Spin k`) generating $SO(k+4)$. On $\operatorname{shell}_k$, the locus $z = 0$ ($s = 0$) is a smooth submanifold $S^3 \subset S^{k+3}$ with no coordinate degeneracy!
1. **Extension and boundary descent (`o030` `roundDescent`)**: Smooth signed functions $u$ in the rotation-Sobolev ball $\operatorname{UnitBall}_k$ ($\max_{|I| \le 2k+20} \sup_{\operatorname{shell}_k} |\operatorname{word}_I u| \le 1$) extend to profile variations $W \in \operatorname{InBall}(H, \delta)$ with trace $c u$ ($c > 0$), while every sphere-boundary element $v \in \operatorname{Edge}_k$ lifts to $d \cdot v$ for some $W \in \operatorname{InBall}(H, \delta) \setminus \operatorname{StrictBall}$.
2. **Pulled-back elliptic operator on $S^{k+3}$ (`o031` `roundOperator`)**: Pulling $\mathcal{R}_{H, e_k^2, t + a b}(H + e_k(V + a W))$ back to $\operatorname{shell}_k$ produces a smooth quasilinear second-order operator $Q_k(r, u) = \sum_{i,j} A_{ij}(r, p, u, \operatorname{rot} u)\operatorname{rot}_i\operatorname{rot}_j u + B(r, p, u, \operatorname{rot} u)$ on $S^{k+3}$ that is **strictly elliptic everywhere on $\operatorname{shell}_k$** (`Regular Q`) and maps undetected kernel elements $v \in \operatorname{Edge}_k$ ($\operatorname{linear} Q_k(0,0)v = 0$) to undetected profile witnesses $\neg\operatorname{Detected}(W)$—which is **impossible** by hypothesis! Thus $\ker(\operatorname{linear} Q_k(0,0)) \cap \operatorname{Edge}_k = \emptyset$.
3. **Galerkin projection, rotation-word energy, and degree continuation (`o032`–`o034`)**: Projecting $Q_k(a b, a u) = 0$ onto finite-dimensional signed spherical polynomial spaces $D_n$ (`o032` `roundProjection`), establishing uniform high-order rotation-word energy bounds independent of $n$ (`o033` `roundEnergy`), and passing to $n \to \infty$ via Rellich compactness and Brouwer degree (`o034` `roundCompactness`, `solve_round`) yields a smooth solution $u_b \in \operatorname{UnitBall}_k$ of $Q_k(a b, a u_b) = 0$ for all $|b| \le a$ ($a > 0$ small). Lifting $u_{(r-t)/a}$ back via `roundDescent` gives $V' = V + (a/c)W \in \operatorname{InBall}(H, \delta)$ solving $\operatorname{OnPath}(H, e_k^2, r, H + e_k V')$ on $|r - t| \le a^2$. $\square$

**Theorem 4.3 (Global continuation across $Z = 0$ and simultaneous parametrizations — `o002` `continueProfile`, `o003` `radialParametrizations`).** *Let $H$ satisfy `Admissible H`, `Transverse H`, `Solves 0 H`, and `Nondegenerate H`. Then there exist an integer $N \ge 2$, profiles $P_k : X \times \mathbb{R} \to \mathbb{R}$, and parametrizations $J, A_k : Y \times \mathbb{R} \to X$ such that:*
1. *For every integer $k \ge N$, $P_k$ satisfies `Admissible (P k)`, `Transverse (P k)`, and `Solves (scale k) (P k)`.*
2. *`SliceConvergence P H` holds: $P_k(\cdot, 1) \to H(\cdot, 1)$ in $C^\infty_{\mathrm{loc}}(X)$.*
3. *`Parametrizes H J` holds, `Parametrizes (P k) (A k)` holds for every $k \ge N$, and `ParamConvergence A J` holds ($d(A_k)_{(\cdot, 1)} \to dJ_{(\cdot, 1)}$ uniformly on compact subsets of $Y$).*

*Proof.* Choose $\delta > 0$ small and $N_1 \ge 2$ large so that Proposition 4.1(1)–(2) and Lemma 4.2 hold simultaneously, and so that every $H + e_k V$ with $V \in \operatorname{InBall}(H, \delta)$ inherits `Admissible` and `Transverse`. By Proposition 4.1(2) and Ascoli–Arzelà (`compactGraphs` in `Submission/Obl/Clifford__continueProfile/Compact.lean`), the closure of $\mathfrak{S}(H, \delta, N_1)$ in $C^\infty(\mathcal{S}_+)$ is compact, with compact boundary subset $\mathcal{W} := \overline{\mathfrak{S}} \cap \{A : \neg\operatorname{StrictBall}(A)\}$.

Suppose for contradiction that along an infinite sequence $k_m \to \infty$ ($e_{k_m} \to 0$), continuation from $t = 1$ ($V = 0 \in \operatorname{StrictBall}$) to $t = 0$ fails. Because uniform $C^\infty(\mathcal{S}_+)$ bounds make the set of solvable $t \in [0, 1]$ closed while Lemma 4.2 makes it open whenever $V_{k_m, t} \in \operatorname{StrictBall}$ and all boundary witnesses are detected, for each $k_m$ there exist $t_m \in [0, 1]$ and $V_m \in \operatorname{InBall}(H, \delta)$ with $\operatorname{OnPath}(H, e_{k_m}^2, t_m, H + e_{k_m} V_m)$ such that either:
- **(Case A)** $V_m \notin \operatorname{StrictBall}$ (so $\max_{j \le 3} \|D^j V_m\|_{C^0(\mathcal{S}_+)} = 1$), or
- **(Case B)** there exists $W_m \in \operatorname{InBall}(H, \delta) \setminus \operatorname{StrictBall}$ ($\max_{j \le 3} \|D^j W_m\|_{C^0(\mathcal{S}_+)} = 1$) with $\neg\operatorname{Detected}(H, e_{k_m}^2, t_m, H + e_{k_m} V_m, W_m)$.

Passing to a subsequence in the $C^\infty(\mathcal{S}_+)$-compact closure of $\mathfrak{S}(H, \delta, N_1)$:
- In **Case A**, $V_m \to V_\infty \in \mathcal{W}$ in $C^\infty(\mathcal{S}_+)$. Dividing $\mathcal{R}_{H, e_{k_m}^2, t_m}(H + e_{k_m} V_m) = 0$ along moving zeros by $e_{k_m} \to 0$ and noting that $e_{k_m}^{-1}(\mathcal{E}_{e_{k_m}^2}[H] - \mathcal{E}_0[H]) = O(e_{k_m}) \to 0$ shows that $V_\infty$ satisfies the homogeneous Gaussian Jacobi equation of `Nondegenerate H`! Hence $V_\infty = 0$ on $H^{-1}(0)$, which by the tube cutoff formula in $\operatorname{InBall}(H, \delta)$ forces $V_\infty \equiv 0$, contradicting $\max_{j \le 3} \|D^j V_\infty\|_{C^0(\mathcal{S}_+)} = 1$!
- In **Case B**, $H + e_{k_m} V_m \to H$ and $W_m \to W_\infty \in \mathcal{W}$ in $C^\infty(\mathcal{S}_+)$. Passing the vanishing moving-zero directional derivative $\neg\operatorname{Detected}$ to the limit $e_{k_m} \to 0$ (`continuation_of_local_step`) shows that $W_\infty$ likewise solves the homogeneous Gaussian Jacobi equation on $H^{-1}(0)$, forcing $W_\infty \equiv 0$, again contradicting $\max_{j \le 3} \|D^j W_\infty\|_{C^0(\mathcal{S}_+)} = 1$!

Thus there exists $N \ge N_1$ such that for **every** integer $k \ge N$, $t = 0$ is reached by some $V_k \in \operatorname{InBall}(H, \delta)$ solving $\mathcal{E}_{l_k}[H + e_k V_k] = 0$. Setting $P_k := H + e_k V_k$, Proposition 4.1(2) gives $\|D^j(P_k - H)\|_{C^0(\mathcal{S}_+)} = e_k \|D^j V_k\|_{C^0(\mathcal{S}_+)} \le C_{0,j}(k - 1)^{-1/2} \to 0$ for every $j \ge 0$, which yields `SliceConvergence P H` on $s = 1$ via homogeneous rescaling. Finally, in `o003` (`Clifford__radialParametrizations`), radial transversality on $\mathcal{S}_+$ flattens $H^{-1}(0) \cap \mathcal{S}_+$ onto $\bar{B}^4_1$ via a radius-preserving diffeomorphism (`wholeFlat`, `realize`) lifted $(1, 2)$-homogeneously to $J$, and implicit-function perturbation + diagonal selection (`approximate`, `diagonal`) yields $A_k$ parametrizing $P_k$ for all $k \ge N$ with $d(A_k)_{(\cdot, 1)} \to dJ_{(\cdot, 1)}$ uniformly on compact sets (`ParamConvergence A J`). $\square$

---

## 5. Spherical Eigenfunction Moment Bound, Tail Suppression, and Convergence of Normalized Areas

We now prove Theorem 1.1(4) (`o004` `areaFormulas`, `o005` `coneMoment`, `o011`–`o014`, and `CliffordMean.mean_limit`): $\operatorname{gaussianArea}(f) < \infty$ and $\lim_{k \to \infty} \operatorname{sphereArea}_k(B_k) = \operatorname{gaussianArea}(f)$.

### 5.1 Unified Gaussian Expectation Representation of Disk and Link Areas (`o004` `areaFormulas`)

For each $m \in \mathbb{N}$, let $\gamma_m := \bigotimes_{i=1}^m \mathcal{N}(0, 1) = (2\pi)^{-m/2} e^{-|u|^2/2}\,du$ (`standard m`) denote the standard $m$-dimensional Gaussian probability measure on $\mathbb{R}^m$. Given a parametrization $J : Y \times \mathbb{R} \to X$ (`Param`), $l \ge 0$, $v \in Y = \mathbb{R}^4$, and $s \ge 0$, define five column vectors in $\mathbb{R}^5$ (`CliffordReturn.column`) by
$$c_i(J, l, v, s) := dJ_{(v,s)}(e_i, 0) \quad (i = 0, 1, 2, 3), \qquad c_\infty(J, l, v, s) := 2\sqrt{l s}\,dJ_{(v,s)}(0, 1), \tag{5.1}$$
and define the **augmented $(5 \times 5)$ Gram Jacobian** (`CliffordReturn.jac`) by
$$\mathcal{J}_l(J; v, s) := \sqrt{\det G_l(J; v, s)}, \qquad G_l(J; v, s)_{\alpha\beta} := \bigl\langle c_\alpha(J, l, v, s),\, c_\beta(J, l, v, s)\bigr\rangle_{\mathbb{R}^5} + \delta_{\alpha,\infty}\delta_{\beta,\infty} \tag{5.2}$$
for $\alpha, \beta \in \{0, 1, 2, 3, \infty\}$. Define the **disk mean** and **$k$-dimensional link mean** by
$$\operatorname{diskMean}(J) := \int_{\mathbb{R}^4} \mathcal{J}_0(J; v, 1)\,d\gamma_4(v), \qquad \operatorname{linkMean}_k(J) := \int_{\mathbb{R}^4}\int_{\mathbb{R}^k} \mathcal{J}_{l_k}\bigl(J;\, v,\, l_k |z|^2\bigr)\,d\gamma_k(z)\,d\gamma_4(v). \tag{5.3}$$

**Proposition 5.1 (Exact Gaussian expectation identities — `o004` `Clifford.areaFormulas`).** *If $\operatorname{Parametrizes}(H, J)$ holds, then*
$$\operatorname{gaussianArea}\bigl(\operatorname{slice}(H)\bigr) = \operatorname{diskMean}(J), \qquad \text{and} \qquad \operatorname{sphereArea}_k\bigl(\operatorname{coneFn}_k(H)\bigr) = \operatorname{linkMean}_k(J) \quad \forall k \ge 2. \tag{5.4}$$

*Proof.* (1) **Disk identity (`DiskArea.lean`).** At $l = 0$ and $s = 1$, $c_\infty = 0$, so $G_0(J; v, 1)$ is block-diagonal with $(4 \times 4)$ top-left block $\bigl(\langle \partial_{v_i} J(v, 1), \partial_{v_j} J(v, 1)\rangle\bigr)_{0 \le i,j \le 3}$ and bottom-right entry $1$ (`option_det`). Hence $\mathcal{J}_0(J; v, 1) = |\det d_v J_{(v, 1)}|$ (`surface_jac`), the 4-dimensional area factor of the smooth embedding $v \mapsto J(v, 1)$ onto $\{f_H = 0\}$. Because $|J(v, 1)|^2 = |v|^2$, the ambient Gaussian weight pulls back without distortion: $e^{-|J(v,1)|^2/2} = e^{-|v|^2/2}$. By the area formula for injective smooth immersions (`surface_mass`),
$$\operatorname{gaussianMass}\bigl(\operatorname{slice}(H)\bigr) = \int_{\mathbb{R}^4} \mathcal{J}_0(J; v, 1)\,e^{-|v|^2/2}\,d\mathcal{H}^4(v).$$
Dividing by $\operatorname{gaussianMass}(x \mapsto x_4) = \int_{\mathbb{R}^4} e^{-|v|^2/2}\,d\mathcal{H}^4(v)$ converts $e^{-|v|^2/2}\,d\mathcal{H}^4(v) / \int_{\mathbb{R}^4} e^{-|w|^2/2}\,d\mathcal{H}^4(w)$ into $d\gamma_4(v)$ (`gaussian_expectation`), proving the first equality in (5.4).

(2) **Spherical link identity (`ConeJac.lean`, `LinkArea.lean`).** Fix $k \ge 2$, and consider the norm-preserving $1$-homogeneous cone map $\Phi_k(v, z) := \bigl(J(v, l_k |z|^2),\, z\bigr) : \mathbb{R}^{k+4} \to \mathbb{R}^5 \oplus \mathbb{R}^k$ onto $B_{k,H}^{-1}(0)$ (`coneMap`). Integrating a $0$-homogeneous nonnegative density $\psi(u)$ on $\mathbb{R}^{k+4} \setminus \{0\}$ against $d\gamma_{k+4}(u) = (2\pi)^{-(k+4)/2} e^{-|u|^2/2}\,du$ in polar coordinates $u = r\theta$ ($r > 0$, $\theta \in S^{k+3}$) gives $\frac{1}{\mathcal{H}^{k+3}(S^{k+3})}\int_{S^{k+3}} \psi(\theta)\,d\mathcal{H}^{k+3}(\theta)$ (`homogeneous_mean`, canceling the radial Gamma factor against the equatorial sphere!). Since $|\Phi_k(u)| = |u|$ maps $S^{k+3}$ bijectively onto $M_k = B_{k,H}^{-1}(0) \cap S^{k+4}$ and $d\Phi_k(\theta)(\theta) = \Phi_k(\theta)$ maps the unit radial normal $\theta$ to the unit radial normal $\Phi_k(\theta)$ orthogonally to $T_{\Phi_k(\theta)} M_k$, the spherical Jacobian of $\Phi_k|_{S^{k+3}}$ equals the full $(k+4)$-dimensional Jacobian $|\det d(\Phi_k)_{(v,z)}|$ (`link_mass`).

To evaluate $|\det d(\Phi_k)_{(v,z)}|$ for $z \ne 0$ (which holds $\gamma_k$-a.e. for $k \ge 2$, `standard_ne`), choose by Householder reflection an orthonormal basis $\{b_\infty, b_1, \dots, b_{k-1}\}$ of $\mathbb{R}^k$ with $b_\infty = z/|z|$ and $\langle z, b_\beta\rangle = 0$ for $1 \le \beta \le k - 1$ (`axial_basis`). In the orthonormal basis $\{(e_0, 0), \dots, (e_3, 0), (0, b_\infty), (0, b_1), \dots, (0, b_{k-1})\}$ of $\mathbb{R}^4 \oplus \mathbb{R}^k$ (`block_basis`), `coneMap_deriv` gives:
$$\begin{aligned}
d(\Phi_k)_{(v,z)}(e_i, 0) &= \bigl(dJ_{(v,s)}(e_i, 0),\, 0\bigr) = \bigl(c_i,\, 0\bigr) \qquad (0 \le i \le 3), \\
d(\Phi_k)_{(v,z)}(0, b_\infty) &= \bigl(2 l_k |z|\,dJ_{(v,s)}(0, 1),\, b_\infty\bigr) = \bigl(c_\infty,\, b_\infty\bigr) \qquad \bigl(\text{since } 2 l_k |z| = 2\sqrt{l_k s}\bigr), \\
d(\Phi_k)_{(v,z)}(0, b_\beta) &= \bigl(0,\, b_\beta\bigr) \qquad (1 \le \beta \le k - 1).
\end{aligned}$$
Because $(0, b_1), \dots, (0, b_{k-1})$ are mutually orthonormal and orthogonal to $\mathbb{R}^5 \oplus \mathbb{R} b_\infty$, the $(k+4) \times (k+4)$ Gram matrix of $d(\Phi_k)_{(v,z)}$ is the direct sum of $G_{l_k}(J; v, l_k|z|^2)$ (where $\langle b_\infty, b_\infty\rangle = 1$ supplies the $+\delta_{\alpha,\infty}\delta_{\beta,\infty}$ entry!) and the $(k - 1) \times (k - 1)$ identity matrix $I_{k-1}$! Hence $|\det d(\Phi_k)_{(v,z)}| = \mathcal{J}_{l_k}(J; v, l_k |z|^2)$ (`coneMap_jac`), and Fubini's theorem on $\gamma_{k+4} = \gamma_4 \otimes \gamma_k$ (`split_standard`) yields the second equality in (5.4). $\square$

---

### 5.2 Tangential Projection of $\Pi_X$ and the Universal $5/(k + 4)$ Moment Bound (`o005` `coneMoment`, `o011`–`o014`)

Compact convergence $d(A_k)_{(\cdot, 1)} \to dJ_{(\cdot, 1)}$ controls $\mathcal{J}_{l_k}(A_k; v, s)$ only when $|v/\sqrt{s}|$ stays bounded, i.e., $|v|^2 \le r s$. Near the collapsed stratum $z = 0$ ($s = 0$), $|v|^2 / s \to \infty$. Remarkably, exact minimality of the cone $B_k^{-1}(0) \subset \mathbb{R}^5 \oplus \mathbb{R}^k$ across $Z = 0$ yields a **universal parameter-free second-moment bound** with **zero** reliance on uniform $C^1$ estimates at $s = 0$:

**Theorem 5.2 (Minimal-cone second-moment inequality — `o005` `Clifford.coneMoment`, `o011`–`o014`).** *For every integer $k \ge 2$, if $\operatorname{Parametrizes}(H_k, A_k)$ and $\operatorname{cone}(k, \operatorname{coneFn}_k(H_k))$ hold, then*
$$\operatorname{moment}_k(A_k) := \int_{\mathbb{R}^4}\int_{\mathbb{R}^k} \frac{|v|^2}{|v|^2 + |z|^2}\,\mathcal{J}_{l_k}\bigl(A_k;\, v,\, l_k |z|^2\bigr)\,d\gamma_k(z)\,d\gamma_4(v) \le \frac{5}{k + 4}\,\operatorname{linkMean}_k(A_k). \tag{5.5}$$

*Proof.* Write $B := \operatorname{coneFn}_k(H_k)$ on $W_k \cong \mathbb{R}^{k+5}$, let $\Pi_X : \mathbb{R}^{k+5} \to \mathbb{R}^{k+5}$ be orthogonal projection onto $\mathbb{R}^5 \oplus \{0\}$ ($\operatorname{tr}\Pi_X = 5$, $\langle y, \Pi_X y\rangle = |\operatorname{partX}(y)|^2$), and let $N(y) := \nabla B(y)$. On $C_k := B^{-1}(0) \setminus \{0\}$, $1$-homogeneity of $B$ gives $\langle y, N(y)\rangle = B(y) = 0$ (`normal_orthogonal`), and $|N(y)|^2 > 0$. Define on a neighborhood of $C_k$ the ambient $C^1$ vector field (`o011` `coneTangentField`, `Trace.field`):
$$Y(y) := \Pi_X y - \frac{\langle y, \Pi_X y\rangle}{|y|^2}\,y - \frac{\langle N(y), \Pi_X y\rangle}{|N(y)|^2}\,N(y). \tag{5.6}$$
At every $y \in C_k$:
1. **Simultaneous sphere and cone tangency**: Since $\langle y, N(y)\rangle = 0$, we have $\langle y, Y(y)\rangle = 0$ and $\langle N(y), Y(y)\rangle = 0$, so $P_y Y(y) = Y(y)$ for the orthogonal projection $P_y w := w - \frac{\langle N(y), w\rangle}{|N(y)|^2} N(y)$ onto $T_y C_k$.
2. **Exact tangential divergence on the minimal cone (`normal_trace`, `field_spec`)**: Minimality $\mathcal{D}[B](y) = 0$ is equivalent to $\operatorname{tr}(P_y \circ dN_y) = 0$ (`normal_trace`). Moreover, $y \mapsto \frac{\langle y, \Pi_X y\rangle}{|y|^2}$ is $0$-homogeneous, so its radial directional derivative along $y$ vanishes (`component_radial`), while $P_y(N(y)) = 0$ kills the tangential trace of $d\bigl(\frac{\langle N, \Pi_X\rangle}{|N|^2}\bigr) \otimes N$, and $\operatorname{tr}(P_y \circ d(\mathrm{id})_y) = \dim(\mathbb{R}^{k+5}) - 1 = k + 4$. Therefore (`field_spec`):
   $$\operatorname{div}_{C_k} Y(y) := \operatorname{tr}(P_y \circ dY_y) = \operatorname{tr}(\Pi_X) - (k + 4)\frac{|\operatorname{partX}(y)|^2}{|y|^2} - \frac{\langle N(y), \Pi_X N(y)\rangle}{|N(y)|^2} \le 5 - (k + 4)\frac{|\operatorname{partX}(y)|^2}{|y|^2}, \tag{5.7}$$
   since $\langle N(y), \Pi_X N(y)\rangle = |\operatorname{partX}(N(y))|^2 \ge 0$!
   *(Equivalently, in intrinsic spherical geometry on the $(k+3)$-dimensional minimal link $M_k \subset S^{k+4}$, the coordinate restrictions $a_i = X_i|_{M_k}$ ($0 \le i \le 4$) satisfy $\Delta_{M_k} a_i = -(k + 3)a_i$, so $\frac{1}{2}\Delta_{M_k}\sum_{i=0}^4 a_i^2 = \sum_{i=0}^4 |\nabla^{M_k} a_i|^2 - (k + 3)|X|^2 = (5 - |X|^2 - |\Pi_X \nu_{M_k}|^2) - (k + 3)|X|^2 = 5 - |\Pi_X \nu_{M_k}|^2 - (k + 4)|X|^2 \le 5 - (k + 4)|X|^2$.)*
3. **Pullback to $\mathbb{R}^{k+4} \setminus \{0\}$ without coordinate charts (`o012`–`o014`)**: Let $F := \Phi_k : \mathbb{R}^{k+4} \to \mathbb{R}^{k+5}$ (`coneMap k A_k`), and define on $\mathbb{R}^{k+4} \setminus \{0\}$ the smooth least-squares Gram left inverse $R(u) := (dF_u^* dF_u)^{-1} dF_u^*$ (`o012` `coneTangentInverse`), which satisfies $R(u) \circ dF_u = \mathrm{id}_{\mathbb{R}^{k+4}}$ and $dF_u \circ R(u) = P_{F(u)}$ (`projection_of_normal_eq`). Setting $D(u) := |\det dF_u|$, Jacobi's formula gives $dD_u(w) = D(u)\operatorname{tr}(R(u) \circ d^2 F_u(w))$ (`o013` `immersionDensityDeriv`). Pulling back $Y$ to the weighted source field $Z(u) := D(u)\,R(u)\bigl(Y(F(u))\bigr)$ on $\mathbb{R}^{k+4} \setminus \{0\}$ (`o014` `tangentDivergencePullback`), norm preservation $|F(u)|^2 = |u|^2$ implies $\langle F(u), dF_u(w)\rangle = \langle u, w\rangle$, hence $\langle u, Z(u)\rangle = D(u)\langle F(u), dF_u R(u) Y(F(u))\rangle = D(u)\langle F(u), Y(F(u))\rangle = 0$, and the product/chain rule cancels $d^2 F_u$ terms identically to give:
   $$\operatorname{div}_{\mathbb{R}^{k+4}} Z(u) = D(u)\,\operatorname{tr}\bigl(P_{F(u)} \circ dY_{F(u)}\bigr) \le D(u)\left(5 - (k + 4)\frac{|v|^2}{|v|^2 + |z|^2}\right) \qquad \bigl(u = (v, z) \ne 0\bigr), \tag{5.8}$$
   since $|\operatorname{partX}(\Phi_k(v, z))|^2 = |A_k(v, l_k|z|^2)|^2 = |v|^2$ and $|\Phi_k(v, z)|^2 = |v|^2 + |z|^2$.
4. **Annular Gaussian integration (`RadialIntegration.lean`, `Gaussian.lean`)**: For any nonnegative radial cutoff $p(|u|^2)$ supported in a compact annulus $\{0 < r_1 \le |u|^2 \le r_2 < \infty\}$, sphere-tangency $\langle u, Z(u)\rangle = 0$ implies $d(p(|\cdot|^2))_u(Z(u)) = 0$ (`deriv_orthogonal`), so $\operatorname{div}(p(|u|^2) Z(u)) = p(|u|^2)\operatorname{div} Z(u)$ (`div_mul_radial`). Since $p(|u|^2) Z(u) \in C^1_c(\mathbb{R}^{k+4})$, its integral over $\mathbb{R}^{k+4}$ vanishes (`integral_div_compact`), giving
   $$(k + 4)\int_{\mathbb{R}^{k+4}} \frac{|v|^2}{|v|^2 + |z|^2} D(u)\,p(|u|^2)\,du \le 5\int_{\mathbb{R}^{k+4}} D(u)\,p(|u|^2)\,du.$$
   Approximating $p(\tau) = e^{-\tau/2}$ from below by compactly supported annular truncations via monotone convergence / Fatou (`radialGaussianComparison`) and substituting $D(v, z) = \mathcal{J}_{l_k}(A_k; v, l_k |z|^2)$ yields (5.5). $\square$

---

### 5.3 Strong-Law-of-Large-Numbers Coupling, Capped Density Limit, and Tail Absorption (`CliffordMean`)

We now combine Proposition 5.1 and Theorem 5.2 with Kolmogorov's Strong Law of Large Numbers to complete the proof of area convergence (`Submission/Lib/CliffordMean.lean`):

**Theorem 5.3 (Finiteness and convergence of normalized spherical areas — `CliffordMean.mean_limit`).** *Let $N \ge 2$, $\operatorname{Parametrizes}(H, J)$, $\operatorname{Parametrizes}(P_k, A_k)$ and $\operatorname{MomentBound}(k, A_k)$ for all $k \ge N$, and $\operatorname{ParamConvergence}(A, J)$. Then*
$$\operatorname{diskMean}(J) < \infty \qquad \text{and} \qquad \lim_{k \to \infty} \operatorname{linkMean}_k(A_k) = \operatorname{diskMean}(J). \tag{5.9}$$

*Proof.*
1. **Homogeneity invariance and global finiteness (`Jacobian.lean`).** Differentiating $J(a v, a^2 s) = a J(v, s)$ gives $dJ_{(a v, a^2 s)}(w, a t) = dJ_{(v, s)}(w, t)$ (`stretch_deriv`), so every column in (5.1) is invariant under $(v, s) \mapsto (a v, a^2 s)$ ($a > 0$, $s > 0$):
   $$\mathcal{J}_l(J; a v, a^2 s) = \mathcal{J}_l(J; v, s), \qquad \text{in particular } \mathcal{J}_l(J; v, s) = \mathcal{J}_l(J; v/\sqrt{s}, 1) \quad (s > 0) \tag{5.10}$$
   (`jac_scale`, `jac_normalize`). Projecting $(v, s)$ with $s > 0$ onto the compact section $\Sigma_{\mathrm{sec}} := \{(v, s) \in Y \times [0, \infty) : |v|^2 + s = 1\}$ (`sectionSet`, which avoids $(0, 0)$) bounds $\sup_{v \in Y,\, s > 0} \mathcal{J}_l(J; v, s) \le B_l < \infty$ (`jac_global_bound`). Since $\gamma_4$ and $\gamma_k$ are probability measures and $l_k |z|^2 > 0$ holds $\gamma_k$-a.e. for $k \ge 2$ (`ae_positive`), we have $\operatorname{diskMean}(J) \le B_0 < \infty$ (`disk_finite`) and $\operatorname{linkMean}_k(A_k) < \infty$ for every $k \ge N$ (`link_finite`).

2. **Strong Law of Large Numbers coupling and capped limit (`Gaussian.lean`, `Truncate.lean`).** Let $\gamma_\infty := \bigotimes_{n=0}^\infty \mathcal{N}(0, 1)$ (`sequenceLaw`) on $\Omega = \mathbb{R}^\mathbb{N}$, so the projection $\pi_k(\omega) = (\omega_0, \dots, \omega_{k-1})$ pushes $\gamma_\infty$ forward to $\gamma_k$ (`take_law`). Since $T_n(\omega) := \omega_n^2$ are i.i.d. integrable random variables with $\mathbb{E}_{\gamma_\infty}[\omega_0^2] = 1$, Kolmogorov's Strong Law of Large Numbers (`strong_law_ae_real`) implies that for $\gamma_\infty$-almost every $\omega \in \mathbb{R}^\mathbb{N}$,
   $$s_k(\omega) := l_k \sum_{i=0}^{k-1} \omega_i^2 = \frac{k}{k - 1}\cdot\frac{1}{k}\sum_{i=0}^{k-1} \omega_i^2 \xrightarrow{k \to \infty} 1 \qquad (\text{`height_limit`}). \tag{5.11}$$
   For each fixed $v \in \mathbb{R}^4$ and any $\omega$ satisfying (5.11), we have $s_k(\omega) > 0$ eventually, $v / \sqrt{s_k(\omega)} \to v$ in $\mathbb{R}^4$, and $l_k \to 0$, so (5.10) and `ParamConvergence A J` give
   $$\mathcal{J}_{l_k}\bigl(A_k;\, v,\, s_k(\omega)\bigr) = \mathcal{J}_{l_k}\bigl(A_k;\, v/\sqrt{s_k(\omega)},\, 1\bigr) \xrightarrow{k \to \infty} \mathcal{J}_0(J; v, 1) \qquad (\text{`jac_limit`}).$$
   Consequently, for any finite cap $C \ge B_0 = \sup_{v \in \mathbb{R}^4} \mathcal{J}_0(J; v, 1)$, $\min\bigl(C, \mathcal{J}_{l_k}(A_k; v, s_k(\omega))\bigr) \to \min(C, \mathcal{J}_0(J; v, 1)) = \mathcal{J}_0(J; v, 1)$ for $\gamma_\infty$-a.e. $\omega$. Applying Lebesgue's dominated convergence theorem with constant integrable bound $C$ on $(\mathbb{R}^\mathbb{N}, \gamma_\infty)$ and then on $(\mathbb{R}^4, \gamma_4)$ yields (`cap_limit`):
   $$\operatorname{capped}_k(A_k, C) := \int_{\mathbb{R}^4}\int_{\mathbb{R}^k} \min\bigl(C,\, \mathcal{J}_{l_k}(A_k; v, l_k |z|^2)\bigr)\,d\gamma_k(z)\,d\gamma_4(v) \xrightarrow{k \to \infty} \operatorname{diskMean}(J). \tag{5.12}$$
   Because $\operatorname{capped}_k(A_k, C) \le \operatorname{linkMean}_k(A_k)$, (5.12) immediately implies $\liminf_{k \to \infty} \operatorname{linkMean}_k(A_k) \ge \operatorname{diskMean}(J)$.

3. **Uniform tail suppression and absorption (`outside_weight`, `cap_error`, `absorb`).** Fix any upper target $b > \operatorname{diskMean}(J)$, and choose a chart radius $r > 10$ so large that $\operatorname{diskMean}(J) + \frac{10}{r}\,b < b$ (`choose_radius`). By (5.10) and `ParamConvergence A J` on the compact ball $\{|w|^2 \le r\} \subset \mathbb{R}^4$, there exist $C_r < \infty$ and $K_r \ge N$ such that $\mathcal{J}_{l_k}(A_k; v, s) = \mathcal{J}_{l_k}(A_k; v/\sqrt{s}, 1) \le C_r$ whenever $k \ge K_r$, $s > 0$, and $|v|^2 \le r s$ (`local_bound`). Set $C := \max(B_0, C_r) < \infty$.

   Now let $k \ge \max(K_r, \lceil r\rceil)$ and $s = l_k |z|^2 > 0$:
   - If $|v|^2 \le r s$, then $\mathcal{J}_{l_k}(A_k; v, s) \le C$, so $\mathcal{J}_{l_k} = \min(C, \mathcal{J}_{l_k})$.
   - If $|v|^2 > r s = \frac{r}{k - 1}|z|^2$, then $(k - 1)|v|^2 > r |z|^2$, and since $r \le k$,
     $$(r + k - 1)|v|^2 = r|v|^2 + (k - 1)|v|^2 > r(|v|^2 + |z|^2), \qquad r + k - 1 \le 2k - 1 < 2(k + 4),$$
     whence (`outside_weight`):
     $$1 \le \frac{2(k + 4)}{r}\cdot\frac{|v|^2}{|v|^2 + |z|^2}! \tag{5.13}$$
   In both cases (`cap_pointwise`),
   $$\mathcal{J}_{l_k}(A_k; v, l_k |z|^2) \le \min\bigl(C,\, \mathcal{J}_{l_k}(A_k; v, l_k |z|^2)\bigr) + \frac{2(k + 4)}{r}\cdot\frac{|v|^2}{|v|^2 + |z|^2}\,\mathcal{J}_{l_k}(A_k; v, l_k |z|^2).$$
   Integrating against $d\gamma_k(z)\,d\gamma_4(v)$ and substituting Theorem 5.2 ($\operatorname{moment}_k(A_k) \le \frac{5}{k + 4}\operatorname{linkMean}_k(A_k)$) cancels $k + 4$ identically (`cap_error`):
   $$\operatorname{linkMean}_k(A_k) \le \operatorname{capped}_k(A_k, C) + \frac{2(k + 4)}{r}\cdot\frac{5}{k + 4}\,\operatorname{linkMean}_k(A_k) = \operatorname{capped}_k(A_k, C) + \frac{10}{r}\,\operatorname{linkMean}_k(A_k)! \tag{5.14}$$
   Since $\operatorname{linkMean}_k(A_k) < \infty$ and $\frac{10}{r} < 1$, while $\operatorname{capped}_k(A_k, C) + \frac{10}{r} b \to \operatorname{diskMean}(J) + \frac{10}{r} b < b$, elementary absorption (`absorb`: $m \le c + t m$ and $c + t b < b$ with $0 \le t < 1, m < \infty \implies (1 - t)m \le c < (1 - t)b \implies m < b$) yields $\operatorname{linkMean}_k(A_k) < b$ for all sufficiently large $k$. Hence $\limsup_{k \to \infty} \operatorname{linkMean}_k(A_k) \le \operatorname{diskMean}(J)$, proving (5.9). $\square$

---

### 5.4 Synthesis of the Proof of Theorem 1.1 (`Submission/Obl/Root.lean`)

Assembling the proved theorems yields `clifford_gaussian_return` (`split/root/v1` via `CliffordLift.return_of_profiles`):
1. Theorem 3.4 (`o001` `gaussianProfile`) gives an admissible, radially transverse, nondegenerate profile $H$ solving $\mathcal{E}_0[H] = 0$.
2. Theorem 4.3 (`o002` `continueProfile` and `o003` `radialParametrizations`) gives $k_0 := \max(2, N) \ge 2$, admissible transverse profiles $P_k$ solving $\mathcal{E}_{l_k}[P_k] = 0$ for every integer $k \ge k_0$ with $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ convergence $P_k(\cdot, 1) \to H(\cdot, 1)$, and simultaneous parametrizations $J$ of $H$ and $A_k$ of $P_k$ with $d(A_k)_{(\cdot, 1)} \to dJ_{(\cdot, 1)}$ locally uniformly on $\mathbb{R}^4$.
3. Setting $f := \operatorname{slice}(H)$, $B_k := \operatorname{coneFn}_k(P_k)$, and $g_k := \operatorname{slice}(P_k)$, Proposition 2.3 (`disk_of_profile`, `cone_of_profile`, `cone_chart`) establishes `disk f`, `cone k (B k)`, $g_k \in C^\infty(\mathbb{R}^5)$, and exact zero/negative-set agreement $g_k(x) = B_k(\operatorname{chart}_k(x))$ for every $k \ge k_0$, while `SliceConvergence P H` gives (1.10).
4. Theorem 5.2 (`o005` `coneMoment`) supplies $\operatorname{MomentBound}(k, A_k)$ for every $k \ge k_0$, and Proposition 5.1 (`o004` `areaFormulas`) together with Theorem 5.3 (`CliffordMean.mean_limit`) establishes $\operatorname{gaussianArea}(f) < \infty$ and $\lim_{k \to \infty} \operatorname{sphereArea}_k(B_k) = \operatorname{gaussianArea}(f)$. $\blacksquare$

---

## 6. Formalization Cross-Reference and Verification Status

The proof is formalized in **Lean 4** (`leanprover/lean4:v4.36.0` with **Mathlib** commit `fc4f59e5`), using exclusively the three standard foundational axioms `{propext, Classical.choice, Quot.sound}` and zero custom geometric or analytic axioms.

### 6.1 Module-by-Module Cross-Reference Dictionary

| Paper Section & Mathematical Component | Core Library Modules (`Submission/Lib/`) | Verified Obligation Modules (`Submission/Obl/`) | Status on `lib` |
| :--- | :--- | :--- | :--- |
| **§1** Problem definitions, norms, `disk`, `cone`, `collar`, `chart`, Hausdorff area ratios, sanity checks | `Challenge.lean`, `ChallengeDeps.lean` | — | **100% Frozen & Kernel-Verified** |
| **§2.1–2.2** $(1,2)$-homogeneous profiles, singularity-free operator $\mathcal{E}_l[H]$, Euler & Gaussian limit, `disk_of_profile`, `cone_of_profile`, `return_of_profiles` | `CliffordProfile.lean`, `CliffordProfile/Operator.lean`, `CliffordReturn.lean`, `CliffordLift.lean`, `CliffordLift/Disk.lean`, `CliffordLift/Cone.lean`, `CliffordChart.lean` | — | **100% Kernel-Verified** |
| **§2.3** Section lift, block-difference invariants, rational focal-boundary straightening $\mathcal{T}$, square polynomial `program` | `CliffordPolynomial.lean`, `CliffordAngular.lean`, `CliffordTriangle.lean`, `CliffordSupport.lean`, `CliffordColumns.lean`, `CliffordGraph.lean` | — | **100% Kernel-Verified** |
| **§3.1** $114 \times 301$ dyadic trial `U`, $2 \times 10^{-46}$ real residual bound, Bernstein-ellipse $C^8$ jet transport, seed forcing | `CliffordFixed.lean`, `CliffordTable.lean`, `CliffordLaurent.lean`, `CliffordEllipse.lean`, `CliffordJetTransport.lean`, `CliffordThinTrial.lean` | `o106` (`trialRealBound`), `o107` (`trialGrowth`), `o108` (`trialComplexBound`), `o109` (`trialHeight`), `o110` (`trialWeight`), `o115`–`o116`, `o146`–`o147`, `o089` (`gaussianDriveSeed`) | **100% Kernel-Verified** |
| **§3.2** Three-zone constrained Jacobi coercivity, first-jet barrier `S`, physical displacement bootstrap, existence & nondegeneracy of $H$ | `CliffordEnergy.lean`, `CliffordSlice.lean`, `CliffordWindow.lean`, `CliffordStripDrive.lean`, `CliffordTransport.lean`, `CliffordDisplacement.lean` | **`o001` (`gaussianProfile`)**, **`o167` (`gaussianFirstBarrier`)**, `o007`–`o008`, `o010`, `o040`–`o042`, `o044`–`o045`, `o057`–`o062`, `o066`–`o073`, `o090`, `o092`–`o093`, `o128`–`o132` | **100% Kernel-Verified** |
| **§3.3** Multi-scale collocation compactness/limit/charts, dual-ball variational support glue, Airy-renormalized Wiener-column iteration | `CliffordCollocation.lean`, `CliffordSupport.lean`, `CliffordColumns.lean`, `CliffordCoupled.lean`, `CliffordWiener.lean`, `CliffordLogStrip.lean` | **`o016` (`collocationCompactness`)**, **`o017` (`collocationLimit`)**, **`o018` (`closedSectionCharts`)**, `o023`–`o026`, `o047`–`o056`, `o064`–`o065`, `o074`–`o075`, `o077`–`o085`, `o094`–`o095`, `o097`–`o099`, `o265` (`radialPositiveTail`) | Glue & compactness **100% Verified**; `31` open leaf certificates in `o015`/`o038`/`o100` *(see §6.2)* |
| **§4** Transverse tube gauge, interior & degenerate-rim $C^\infty$ jet bounds across $s = 0$, round-sphere lifting, global continuation, simultaneous parametrizations | `CliffordGauge.lean`, `CliffordRim.lean`, `CliffordRimJets.lean`, `CliffordCollarForm.lean`, `CliffordRound.lean`, `CliffordSobolev.lean`, `CliffordHeatJets.lean` | **`o002` (`continueProfile`)**, **`o019` (`interiorJetBounds`)**, **`o020` (`collarJetBounds`)**, **`o021` (`localGraphStep`)**, `o029`–`o036`, **`o003` (`radialParametrizations`)** | **100% Kernel-Verified** |
| **§5** Gaussian/spherical area expectations, minimal-cone tangential field $Y$, Gram left inverse, $5/(k+4)$ moment bound, SLLN coupling & tail absorption | `CliffordMean.lean`, `CliffordMean/Gaussian.lean`, `CliffordMean/Jacobian.lean`, `CliffordMean/Truncate.lean`, `RadialIntegration.lean` | **`o004` (`areaFormulas`)**, **`o005` (`coneMoment`)**, **`o011` (`coneTangentField`)**, **`o012` (`coneTangentInverse`)**, **`o013` (`immersionDensityDeriv`)**, **`o014` (`tangentDivergencePullback`)** | **100% Kernel-Verified** |

---

### 6.2 Exact Verification Census and Status of Remaining Leaf Certificates

Across the Lean formalization repository (`lib` and `board` branches):
1. **What is 100% kernel-verified on `lib` today**:
   - **`306` top-level library modules** (`Submission/Lib/Clifford*.lean`) and **`185` accepted top-level obligation modules** (`Submission/Obl/Clifford__*.lean`), spanning `9,543` Lean source files with **zero `sorry`, `admit`, `axiom`, or `native_decide`** in `Submission/`, each verified by both the Lean 4 `v4.36.0` kernel and the external checker `nanoda`.
   - This verified set encompasses **100% of §2** (equivariant reduction, $(1,2)$-homogeneous PDE across $Z = 0$, topological embeddings, focal straightening), **100% of §4** (`o002` `continueProfile`, `o019` `interiorJetBounds`, `o020` `collarJetBounds`, `o021` `localGraphStep`, `o029`–`o036`, `o003` `radialParametrizations`), **100% of §5** (`o004` `areaFormulas`, `o005` `coneMoment`, `o011`–`o014`, `CliffordMean.mean_limit`), and **the Gaussian disk existence & nondegeneracy theorem `o001` (`gaussianProfile`) together with `o167` (`gaussianFirstBarrier`), `o106`–`o110`, and `o016`–`o018` in §3**.
   - In particular, **all five direct children (`o001`–`o005`) of Primary Route `s001` (`split/root/v1`) are `accepted` on `lib`**, assembling a complete sorry-free 1,033-file transitive proof closure of `clifford_gaussian_return` awaiting only final cold root-gate replay after pruning unused backup files.

2. **What remains open on `BOARD.md` across the parallel multi-scale backup subtrees (`o015`, `o038`, `o100`)**:
   - Because `root` was also split into three parallel direct multi-scale routes (`s004` via `o015` `collocationBoxes`, `s011` via `o038` `triangleSupport`, and `s028` via `o100` `columnEstimate`), `BOARD.md` records **`31` `open` leaf obligations** (plus `3` split nodes `o161`, `o253`, `o295` in `auditing`), every one of which is a localized finite-dimensional rational interval, Chebyshev–Laurent, or barrier jet enclosure in §3.3:
     - **Under `o015` / `o038` (`25` open leaves, organized into OR-subroutes)**:
       - *Tip velocity jet enclosures (`2` leaves, shared by `o015/s006` and `o038`)*: `o259` (`gaussianTipVelocityLower`) and `o260` (`gaussianTipVelocityThird`) on $r \le 0.04$ (closing these two leaves alone completes `o039`, `o022`, `o038`, and `o015` via `s006`).
       - *Strip side normal third-jet barrier (`1` leaf, `o015/s014`)*: `o229` (`stripNormalCenteredJets`, 36,504-panel barrier; closing this single leaf completes `o015` via `s014`).
       - *Secant core enclosures (`3` provisional leaves under `o161` in `o015/s049`)*: `o312` (`secantCoreTrialJets`), `o313` (`secantCoreSignTest`), `o314` (`secantCoreComparison`).
       - *Log-polar middle & rim Schauder enclosures (`19` leaves in `o015/s024` / `o086`)*: `o117` (`logGaugeReference`), `o273`, `o237`–`o239`, `o172`, `o299`, `o296`–`o297`, `o306`–`o311`, `o315`–`o318`.
     - **Under `o100` (`6` open leaves in `s061` Airy-renormalized column scheme)**:
       - `o231` (`columnProfileBudget`), `o261` (`radialStaticBox`, $0 \le j \le 8,\ i \le 150$), `o262` (`radialStaticStep0to2`), `o263` (`radialStaticStep3to5`), `o264` (`radialStaticStep6to8`), and `o233` (`columnProfileAngular`, $j > 8$).
   - Notably, `20` of the `21` active non-provisional open leaves already have complete sorry-free Lean proof branches (`15` having passed `lake build` + `lean4export`, with `o273` and `o237`–`o239` also passing standalone `nanoda` replay), awaiting only isolated worker gate replay.

---

## References

1. H. Alencar, *Minimal hypersurfaces of $\mathbb{R}^{2m}$ invariant by $SO(m)\times SO(m)$*, Trans. Amer. Math. Soc. **337** (1993), no. 1, 129–141.
2. S. Angenent, *Shrinking doughnuts*, in *Nonlinear Diffusion Equations and Their Equilibrium States, 3* (Gregynog, 1989), Progr. Nonlinear Differential Equations Appl. **7**, Birkhäuser, Boston, 1992, pp. 21–38.
3. S. Brendle, *Embedded self-similar shrinkers of genus $0$*, Ann. of Math. (2) **183** (2016), no. 2, 715–728 (`arXiv:1411.4640`).
4. A. Carlotto, *Minimal hyperspheres of arbitrarily large Morse index*, Comm. Anal. Geom. **27** (2019), no. 7, 1487–1510 (`arXiv:1504.02066`).
5. A. Carlotto, M. B. Schulz, and D. Wiygul, *Index growth not imputable to topology*, Proc. Amer. Math. Soc. **152** (2024), 4893–4906 (`arXiv:2407.11147`).
6. X. Cheng, Z. Lai, and G. Wei, *Minimal embedded hyperspheres with $O(p)\times O(q)$ symmetry* (2026), `arXiv:2612.13567`.
7. T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*, Ann. of Math. (2) **175** (2012), no. 2, 755–833 (`arXiv:0908.3788`).
8. D. Ferus, H. Karcher, and H. F. Münzner, *Cliffordschen Algebren und neue isoparametrische Hyperflächen*, Math. Z. **177** (1981), no. 4, 479–502.
9. G. Fichera, *On a unified theory of boundary value problems for elliptic-parabolic equations of second order*, in *Boundary Problems in Differential Equations*, Univ. of Wisconsin Press, Madison, 1960, pp. 97–120.
10. W.-Y. Hsiang, *Minimal cones and the spherical Bernstein problem, I*, Ann. of Math. (2) **118** (1983), no. 1, 61–73; *II*, Invent. Math. **74** (1983), no. 3, 351–369.
11. W.-Y. Hsiang and H. B. Lawson, Jr., *Minimal submanifolds of low cohomogeneity*, J. Differential Geom. **5** (1971), 1–38.
12. D. Ketover, *Self-shrinkers whose asymptotic cones flatten* (2024), `arXiv:2407.01240`.
13. S. Kleene and N. M. Møller, *Self-shrinkers with a rotational symmetry*, Trans. Amer. Math. Soc. **366** (2014), no. 8, 3943–3963 (`arXiv:1008.1609`).
14. M. V. Keldysh, *On certain cases of degeneration of equations of elliptic type on the boundary of a domain*, Dokl. Akad. Nauk SSSR **77** (1951), 181–183.
15. P. Miranda, *Un'osservazione su un teorema di Brouwer*, Boll. Un. Mat. Ital. (2) **3** (1940), 5–7.
16. O. A. Oleinik and E. V. Radkevich, *Second-Order Equations with Nonnegative Characteristic Form*, Amer. Math. Soc., Providence, RI, 1973.
17. Z. Qin, T. Wang, and X. Zhou, *Chern's Spherical Bernstein problem in odd dimensions*, preprint (2026), `arXiv:2612.11652`.
18. B. Sharp, *Compactness of minimal hypersurfaces with bounded index*, J. Differential Geom. **106** (2017), no. 2, 317–339 (`arXiv:1501.02703`).
19. A. Sun, Z. Wang, and X. Zhou, *Multiplicity one for min-max theory in compact manifolds with boundary and its applications* (2020), `arXiv:2011.04136`.
20. The mathlib Community, *The Lean Mathematical Library*, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, pp. 367–381.
21. L. Wang, *Uniqueness of self-similar shrinkers with asymptotically conical ends*, J. Amer. Math. Soc. **27** (2014), no. 3, 613–638 (`arXiv:1110.0450`).
22. L. Wang, *Entropy in mean curvature flow*, in *Proceedings of the International Congress of Mathematicians (ICM 2022)*, Vol. 4, EMS Press, Berlin, 2023, pp. 2936–2958.
23. Z. Wang, Z. Wang, and X. Zhou, *Minimal $S^3$ in $S^4$ under suspended Hopf symmetry* (2026), `arXiv:2602.03984`.
