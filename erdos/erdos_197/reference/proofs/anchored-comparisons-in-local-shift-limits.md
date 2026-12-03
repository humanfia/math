# Anchored comparisons in local shift limits

**PROVED**

Assume that a two-set solution gives a rank model at scales $N_j$. Fix a compact positive real band $I$ of nonzero length. Sample an integer $n$ uniformly from $N_j I$. Retain the joint colour and rank configuration
\[
X_{\ell,j}(s)=\big(c(2^\ell n+s),r_j(2^\ell n+s)\big),\qquad \ell\ge0,\ s\in\mathbb Z,
\]
along with its real and phase coordinates. Coordinates which are not positive integers can be assigned arbitrary labels, since for each fixed coordinate this only affects finitely many indices. In any joint weak limit there is a shift $T$ that preserves the law. Its action on the configurations is $X_\ell(s)\mapsto X_\ell(s+2^\ell)$, and on the real and phase coordinates it is $(x,\xi)\mapsto(x,\xi+\delta)$. Write $\mathcal I$ for its invariant sigma-algebra.

For every colour $C$, every $\ell$ and every fixed offsets $s,t$, the conditional rank distributions for colour $C$ at $X_\ell(s)$ and $X_{\ell+1}(t)$ satisfy the following separation. Almost everywhere where both conditional colour masses are positive, the essential supremum of the target ranks is at most the essential infimum of the source ranks. In particular the joint limit has no strictly increasing rank pair of the same colour at these two sites. The latter conclusion holds for every offset $t$, independently of the colour of the corresponding integer anchor $2s-t$.

## The shift process

The configuration coordinates belong to a countable product of compact spaces. Including the old real and ambient phase coordinates still gives compactness on the fixed band. Pass to a joint weakly convergent subsequence. For each fixed configuration coordinate the limiting rank law is atomless by the rank bound in `measurable-rank-limit.md`. In detail, $n\mapsto2^\ell n+s$ is injective, and the scaled entries in this coordinate stay in a bounded real band. The exponential weights used in the rank measure are bounded below on that band. The probability of a rank interval of length $h$ is thus bounded by a constant times $h+1/N_j$. This gives zero limiting mass at each rank endpoint. The change from $n$ to $n+1$ loses only boundedly many entries at the real band boundaries. The phase shift tends to $\delta$. Testing on continuous functions of finitely many coordinates proves invariance and then extends to the entire product law.

Fix separated rank intervals with the lower one at the source. Let $F$ and $J$ be the indicators of colour $C$ and membership in the respective bins at $X_\ell(s)$ and $X_{\ell+1}(t)$. Let $b=2^{\ell+1}$ and $a_0=2s-t$. For any fixed integer $h$ such that $a=a_0+bh$ is positive and has colour $C$, the values tested by $F$ and $J\circ T^{-h}$ are the midpoint $2^\ell n+s$ and the reflection $2^{\ell+1}n+t-bh$ from anchor $a$. The anchor precedes all sufficiently large entries of colour $C$. Therefore the two bins cannot occur together for large $j$. Atomlessness at the bin endpoints permits passage to the weak limit, giving
\[
\int F(J\circ T^{-h})\,d\mu=0 .
\]

## Extending the comparison to the invariant sigma-algebra

The unitary spectral theorem writes the correlation sequence $u(h)=\int F(J\circ T^{-h})\,d\mu$ as the Fourier coefficients of a finite complex measure on the circle. Its atomic part gives a uniformly absolutely convergent sum $u_{\mathrm a}(h)$ of exponentials. For the continuous part $u_{\mathrm c}$ one has
\[
\lim_{L\to\infty}\frac1L\sum_{h=1}^L|u_{\rm c}(h)|^2=0.
\]
To see this, expand the squared coefficients as a double integral against the continuous measure and its conjugate. The averaged exponential tends to zero away from the diagonal and is bounded by one. The two total variation measures give the diagonal measure zero, so dominated convergence applies.

Suppose $u_{\rm a}(h_0)\ne0$ for some integer $h_0$. Approximate it uniformly by a finite sum of its exponentials. There is then a fixed Bohr neighbourhood of the finite phase vector at $h_0$ on which $|u_{\rm a}(h)|$ is bounded below by a positive constant. The anchor times $h$ with $a_0+bh$ of colour $C$ occupy a positive proportion of $[1,L]$ in that neighbourhood for all large $L$. To apply `bohr-annulus-density.md`, replace each fixed phase $\theta$ on the $h$ coordinate by $\theta/b$ on the $a$ coordinate. Translate the angular test by $a_0\theta/b$ and include the residue $a_0$ modulo $b$. The resulting relatively open Bohr condition is nonempty because it contains the phases at $a_0+bh_0$. Restrict $a$ to an interval contained in $a_0+b[1,L]$ of fixed endpoint ratio greater than two. The cited density result gives the positive proportion. On these anchor times, $u(h)=0$, so the lower bound for $|u_{\rm a}(h)|$ contradicts the square-average limit for $u_{\rm c}$.

Thus $u_{\rm a}(h)=0$ for every integer $h$. The Cesàro correlation mean is zero by the square-average limit. The mean ergodic theorem identifies this mean as
\[
\int \mathbb E(F\mid\mathcal I)\,\mathbb E(J\mid\mathcal I)\,d\mu .
\]
Both factors are nonnegative, so they have product zero almost everywhere. Taking countably many separated bins yields the stated separation on the invariant sigma-algebra. It also implies $F(J\circ T^h)=0$ almost surely for every fixed $h$. Indeed, the set on which the first conditional expectation is positive is invariant, the second conditional expectation vanishes there, and $F$ vanishes off that set. $\square$
