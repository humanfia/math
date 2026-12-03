# Colour support of moving anchors and secondary scales

**PROVED**

Use a rank model at scales $N_j$ as in `anchored-rank-limits.md`. Embed the phase group $G$ in the ambient product of circles used for the empirical phase points $\omega_j(n)$. For each colour $C$, let $\mathcal A_C$ consist of the limits of triples
\[
\big(n_j/N_j,\omega_j(n_j),r_j(n_j)\big)
\]
along subsequences of actual entries $n_j$ of colour $C$, with finite real coordinate. Write $E_C$ for the projection of $\mathcal A_C$ to the real and phase coordinates.

1. The sets $\mathcal A_C$ and $E_C$ are closed. The two sets $E_C$ cover $[0,\infty)\times G$.
2. At almost every point $p$ where the conditional colour weight $p_C(p)$ exceeds $1/2$, the section $\mathcal A_C(p)$ consists of the single conditional rank $r_C(p)$. Consequently every actual colour-$C$ entry sufficiently close to $p$ at a sufficiently large index has rank arbitrarily close to $r_C(p)$.
3. There is a secondary rank model at scales $M_j\to\infty$ with $M_j/N_j\to0$ and a phase projection $\pi\colon G'\to G$ that retains all old phase coordinates. If $W_C=\{\alpha:(0,\alpha)\notin E_C\}$, then in this secondary model $p_C'=0$ almost everywhere on $(0,\infty)\times\pi^{-1}(W_C)$. This holds for both colours in the same secondary model.

## Closed supports and comparisons

Every bounded-real cluster point has phase in $G$. Each relation of the old phase group corresponds to an adjusted frequency $o(1/N_j)$, so all its evaluations tend to zero on such entries. The limit sets are closed by a diagonal choice of indices tending to infinity. The rank coordinate is in the compact interval $[0,1]$, which makes their projections closed. At any point with positive real coordinate, equidistribution supplies an entry of some colour in every neighbourhood at all large indices. Taking a sequence of shrinking neighbourhoods and extracting a colour and rank subsequence gives membership in one $E_C$. Closedness then gives the covering at real coordinate zero.

At almost every point where $p_C>0$, its conditional rank belongs to $\mathcal A_C$. Indeed the joint weak measure on a compact positive band, including rank, is given by the conditional law. One obtains the weak convergence by approximating continuous rank tests with functions constant on dyadic bins. Its support is contained in the limit set of the actual colour-$C$ entries. Almost everywhere on $p_C>0$ the law of its rank is supported on the single conditional rank.

The comparison from `moving-anchor-rank-tests.md` extends to any limiting anchor $p=(s,\alpha)$ with $s\ge0$. Replace the reflected point $(2x,2\xi-\alpha)$ in that proof by $(2x-s,2\xi-\alpha)$. Restrict the source to compact positive bands where the target real coordinate is also positive. The affine real change of variables has the same density factor $1/2$. The affine phase map is still injective with its image the designated parity coset. Thus the limiting reflected marginal is the label evaluated at the new reflected point, and the joint-law argument forcing comparisons where colour weights sum to more than one is unchanged. If the anchor is numerically above the midpoint, the AP is read from larger to smaller rather than from smaller to larger. In either case an increasing pair of midpoint and reflected ranks bounds the anchor rank below by the midpoint rank, and a decreasing pair bounds it above. The case of an equal anchor and midpoint is one summand at most and can be omitted.

Fix a rational rank interval $J$ and restrict the set $\{p_C>1/2,\ r_C\in J\}$ to a compact positive band. The four-term ladder argument of `dense-joint-support-and-binary-ranks.md` applies to this set. Its integrated rank law is atomless because $p_C>0$. For almost every anchor point in the set, positive-measure families of reflected pairs in the same set exhibit each strict comparison. Their two colour weights have sum greater than one. The preceding comparisons force every attainable anchor rank into $\overline J$. Exhausting the positive real line by bands and using the countable rational intervals around the conditional rank proves the single-rank assertion. The uniform assertion follows from closedness of the limit set and compactness of the rank interval. A sequence violating uniformity would have a rank cluster point different from $r_C(p)$ at the same limiting point $p$.

## One secondary model retaining all forbidden phases

For any $\alpha\in W_C$, there is an open ambient finite-coordinate cylinder $U$ about $\alpha$ and an $\varepsilon>0$ such that for all sufficiently large $j$, every actual entry $n$ with $0<n\le\varepsilon N_j$ and $\omega_j(n)\in U$ has the other colour. Otherwise take shrinking cylinders and shrinking positive upper bounds, choose the offending entries at indices tending to infinity, and extract their ranks. The limit would belong to $\mathcal A_C$ at $(0,\alpha)$.

Choose $M_j$ to be powers of two with $M_j/N_j\to0$, slowly enough that for each sequence $\beta_j$ of adjusted old frequencies representing a nonzero character of $G$,
\[
M_j\|\beta_j\|_{\mathbb R/\mathbb Z}\longrightarrow\infty .
\]
Such a choice follows by enumerating the countable old group of character sequences. For the first $k$ nonzero tests, require $N_j\|\beta_j\|\ge 2^{2k}$ and $N_j\ge 2^{2k}$ before using $M_j=2^{-k}N_j$. Each requirement holds eventually, and $k$ can tend to infinity sufficiently slowly. For an old relation, $\beta_j=o(1/N_j)$, so its drift on the secondary scale is zero.

In the secondary frequency construction include all the adjusted old sequences as additional generators. They can be retained by the argument in `bohr-annulus-density.md` allowing extra sequences outside the cyclic grids. The Fourier approximation there uses proximity to a selected frequency with rescaled difference tending to a finite real number. It applies to these extra sequences by that same test. Extend the secondary drift to vanish on the subgroup of adjusted old sequences. This is consistent because its intersection with the subgroup of finite secondary drifts consists only of old relations, all of secondary drift zero. The old dual group embeds in the new dual group. Restriction of homomorphisms gives $\pi$, and it is surjective by extension of circle-valued homomorphisms using roots. The images of the new empirical phases in the old ambient coordinates are the old empirical phases. The new unit-shift point projects to the old unit-shift point.

For every compact positive real band at scale $M_j$, its integer entries are eventually at most $\varepsilon N_j$. The exact colour exclusion on $U$ therefore passes to the secondary colour weight by weak convergence against continuous tests supported in the inverse image of $U$. Use a countable collection of such cylinders covering $W_C$ and exhaust the positive real line by compact bands. The same subsequence, scales, and projection work for both colours. $\square$
