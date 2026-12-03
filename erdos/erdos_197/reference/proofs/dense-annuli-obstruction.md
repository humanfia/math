# Two anchors exclude asymptotically full annuli of ratio greater than two

**PROVED**

In a two-set solution, neither colour can have density tending to one along integer intervals $[aN_j,bN_j]$ for any fixed $0<a<b$ with $b>2a$ and any sequence $N_j\to\infty$. The same holds in each fixed affine residue class after rescaling that class to the positive integers.

## Reduction to a full real interval

Suppose a colour $C$ has such intervals. Replace $N_j$ by the greatest power of two at most $N_j$ and pass to a subsequence on which the ratio of the original scale to the replacement tends to $v\in[1,2]$. Choose $a',b'$ strictly inside $(av,bv)$ with $b'>2a'$. The scaled windows $[a',b']$ then have density tending to one in $C$. Use these powers of two and rename the interval $(a,b)$.

In the rank model of `anchored-rank-limits.md`, we have $p_C=1$ almost everywhere on $(a,b)\times G$. This follows from weak convergence and the vanishing proportion of the other colour there. The rank $r_C(x,\xi)$ is defined and unique almost everywhere there. The single-phase progression property in `measurable-rank-limit.md` makes it constant in $x$ for almost every $\xi$, by the full-interval fact in `atomic-measurable-ranks.md`. Denote it by $R(\xi)$. Its law on $G$ is atomless by the weighted rank marginal and the positive weight of $(a,b)$.

By `reflection.md` there are consecutive anchors $f,f+1$ of colour $C$. For both $s=f$ and $s=f+1$, the anchored marginal inequality with $p_C=1$ gives
\[
R(2\xi-s\delta)\le R(\xi)
\]
for almost every phase. The two real arguments $x,2x$ are in $(a,b)$ on the positive-measure interval $(a,b/2)$. The affine transformations preserve the relevant null-set assertions.

## The two maps leave no varying rank

The maps $\xi\mapsto 2\xi-f\delta$ and $\xi\mapsto 2\xi-(f+1)\delta$ have images in the two parity cosets, and each sends Haar measure to the uniform measure on its coset. Averaging the two inequalities gives equality of the integrals on the two sides. Hence both inequalities are equalities almost everywhere. Preimages of null sets under these maps are null, so iteration gives
\[
R(2^k\xi-t\delta)=R(\xi)
\]
for every integer $t$ from $(2^k-1)f$ to $(2^k-1)f+2^k-1$, for almost every $\xi$. These $2^k$ choices are the binary sums of the two anchor values at successive steps. The maps give the distinct cosets modulo $2^kG$. Each coset has measure $2^{-k}$ by iteration of the two-branch decomposition, and each map sends Haar measure to the normalized measure on its coset.

Use the discrete character group $\Gamma/D$ of the scaling limit. For any member $\gamma$ of it, average the equality over the cosets against the complex conjugate of its character. With $e(u)=\exp(2\pi i u)$ this gives
\[
\widehat R(\gamma)=\widehat R(2^k\gamma)\frac1{2^k}
\sum_{t=(2^k-1)f}^{(2^k-1)f+2^k-1} e(t\gamma(\delta)).
\]
If $\gamma(\delta)\ne0$ in the circle, the geometric average tends to zero. If $\gamma(\delta)=0$ and $\gamma\ne0$, the character has infinite order. Indeed, if some positive integer $m$ kills it, then for the representative frequency sequence we have $m\gamma_j=s/N_j\pmod1$ eventually, for a dyadic $s$. Its limit modulo one is zero. Taking the small signed representative, we therefore have $\gamma_j=s/(mN_j)$ eventually. The frequency grids then make $s/m$ dyadic, which puts the sequence in $D$ and gives the zero character. Thus for a nonzero character with $\gamma(\delta)=0$ the characters $2^k\gamma$ are distinct. Bessel's inequality gives $\widehat R(2^k\gamma)\to0$.

All nontrivial Fourier coefficients of $R$ vanish. The coordinate characters separate points of $G$ and trigonometric polynomials are dense, so $R$ is constant almost everywhere. This contradicts its atomless law. An affine residue class can be rescaled because the restrictions of both enumerations to it preserve the progression property and have type $\omega$. Each colour is infinite there by the single-colour obstruction on an arithmetic tail. $\square$
