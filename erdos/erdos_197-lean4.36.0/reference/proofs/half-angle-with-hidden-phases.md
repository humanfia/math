# Half-angle colours with additional phase coordinates

**PROVED**

A rank limit of a two-set solution cannot have deterministic colours given by the two halves of a single phase character $\gamma$ vanishing on $H$, with the angular boundary at zero, throughout a numerical interval $J=(a,b)$ of ratio $b/a>2$. The full phase group and the dependence of the ranks on the hidden phase coordinates are arbitrary.

## The two affine maps on the kernel

Use the notation and lift $u(t)$ of `rational-phase-rank-factor.md`. Write $C$ for the colour filling the angular interval $(1/2,1)$ throughout $J$. The rank in this chart is a single function $R$ of $\kappa\in K$ almost everywhere. First it is independent of the numerical real coordinate within $J$ by single-phase interval constancy in `atomic-measurable-ranks.md`. Then the single-kernel swap in the angle and the same interval constancy give independence of the angle. The argument uses the atomless integrated rank law and the absence of angular carry on progressions in the chart. The Haar law of $R$ is atomless. It satisfies the progression rule on $K$ by testing with real and angular progressions inside the chart. By the Fourier argument of `rational-phase-rank-factor.md`, it is a function of the restrictions of the characters $\eta$ with $m\eta=k\gamma$. All reflected-pair tests below use numerical source coordinates in $J\cap(J/2)$, which has positive length. Thus both terms remain in the part of the model with the common rank.

The maps of interest on $K$ are
\[
T_{e,h}(\kappa)=2\kappa-h+e u(1),\qquad e\in\{0,1\},\quad h\in H.
\]
Doubling is injective on $K$, and $2K$ has index four in $K$. In fact the part $K\cap2G$ has index two by global parity, since $H\subset K$ contains both parities. Every element of $K\cap2G$ has a unique half in $G$. The angle of this half is either zero or $1/2$. The first case gives $2K$, and the second case gives $2K+u(1)$ using $u(1)=2u(1/2)$. This proves the index and the four-coset decomposition. In particular the affine maps on $K$ preserve null sets under pullback.

The fixed anchors of $C$ give $R(T_{1,h}\kappa)\le R(\kappa)$ almost everywhere for every $h\in H$. Use source angles in $(3/4,1)$, whose reflected angles about an anchor of angle zero have carry 1 and remain in $(1/2,1)$. The anchored inequality applies with both weights one and the anchor phases dense in $H$. To extend from the dense set, test existence of an increase across fixed separated rank bins. The overlap in these bins is continuous in $h$ by $L^1$ translation continuity on $K$ and the finite index of $2K$. The inequality is strict almost everywhere for each $h$ by `rank-ties-near-a-reflection-anchor.md` applied to the whole group $K$.

Take $h$ Haar random in $H$, $\kappa$ Haar random in $K$ independently, and $e$ uniform on $\{0,1\}$. Then $T_{e,h}(\kappa)$ is Haar in $K$. For each $h$, random $e$ selects uniformly between the two cosets of $2K$ in its parity. Random $h$ selects each parity with probability one half. The mean of the rank at the target equals its mean at the source. Since the carry-1 inequality is strict, some $h_0\in H$ has a set of positive measure with $R(T_{0,h_0}\kappa)>R(\kappa)$. Choose strictly separated bins for this increase so that the source bin lies above a threshold $t_0$ with $|\{\kappa:R(\kappa)<t_0\}|>0$. This is possible by atomlessness. On that latter set the carry-1 rank strictly decreases almost everywhere, so choose separated bins for a decreasing pair with source bin strictly below $t_0$.

## Accessing both rank tests with a small anchor

For a fixed branch and two bins, the overlap is continuous when $h$ is replaced by any element of $K$. It factors through the torsion character projection of $K$, because the two rank bin functions factor through that projection. Both chosen overlaps therefore remain positive whenever a finite list of characters $\eta$ with $m\eta=k\gamma$ reads sufficiently close to their values at $h_0$ on the kernel element. We may choose a closed smaller window of kernel values satisfying this condition with its relative interior containing $h_0$.

Use representatives $\gamma_j\to0$ in signed form. Pass to a subsequence along which their signs are constant. We may take the sign positive by replacing $\gamma$ with $-\gamma$ and swapping the colour names if needed. Put $P_j=1/\gamma_j$, so $P_j\to\infty$ and $P_j/N_j\to0$. Let $\lambda=1/64$ and take integers $a$ with $\lambda P_j\le a\le3\lambda P_j$. For each of the finitely many tested characters, the relation $m\eta=k\gamma$ in the phase group gives
\[
\eta_j-\ell(\eta)/N_j-\eta(\delta)
=d(\eta)\bigl(\gamma_j-\ell(\gamma)/N_j\bigr)+o(1/N_j)
\]
in small signed representatives. Indeed the corresponding frequency relation has drift $m\ell(\eta)-k\ell(\gamma)$, and the constant term is a multiple of $1/m$ fixed by the limit evaluation. The angular coordinate of $\omega_j(a)$ lies between $\lambda-o(1)$ and $3\lambda+o(1)$ without wrapping. Subtracting $u$ of that angle from its tested coordinates thus leaves $a\eta(\delta)$ up to $o(1)$, uniformly on the annulus. The fixed Bohr condition that these evaluations lie near $h_0(\eta)$ is nonempty because $h_0$ lies in the closure of the cyclic orbit. Take it small enough that its closure lies inside the window giving both overlaps. The Bohr-annulus density result supplies colour-$C$ anchors $a_j$ in that condition on the indicated numerical annulus. Pass to convergent phase and rank subsequences. Their phase limit has the form $u(\tau)+h$ with $\tau\in[\lambda,3\lambda]$ and $h\in K$ satisfying both overlaps.

For this phase limit, source angles in $(1/2+\lambda/8,1/2+\lambda/4)$ reflect into $(1/2,1)$ with carry 0. Source angles in $(7/8,9/10)$ reflect into the same interval with carry 1. In each chart the kernel target under reflection is $T_{e,h}\kappa$. Each overlap has weight sum two on a positive-measure real and phase set. The increasing carry-0 test gives the anchor rank a lower bound from a source bin strictly above $t_0$. The decreasing carry-1 test gives it an upper bound from a source bin strictly below $t_0$. These are incompatible by `moving-anchor-rank-tests.md`. $\square$
