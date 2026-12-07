# Real colour profiles that flip on doubling

**PROVED**

No rank scaling limit from a putative solution has a real-only colour profile $c$ satisfying $c(2x)=1-c(x)$ for almost every $x$ in some interval $(0,L)$ with $L>0$.

## A global flip and simultaneous rank levels

First suppose the flip holds for almost every positive $x$. We may discard the union of the dyadic dilations of the null exceptional set. If there are no pure real intervals, the no-pure-interval argument in `near-maximal-real-rank-components.md` already excludes the profile.

For a pure interval $I=(a,b)$, every $2^k I$, with $k\in\mathbb Z$, is pure. Write $R_k$ for the common phase rank function on that interval. It is defined up to Haar null sets as in `near-maximal-real-rank-components.md`. Group real points of each colour by the entire sequence of phase rank functions at $2^k x$, for all $k\in\mathbb Z$. The colour at each coordinate of this sequence is determined by the original colour and the parity of $k$. Each resulting level is measurable by comparing its functions in $L^1$ on the phase group. It is reflection-closed in its original colour. For two points in the level, dilate their progression to each $k$ and use the same-colour adjacent-tie rule in almost every phase. Countably many such conclusions suffice. Each pure interval has a single level almost everywhere.

Use the near-maximal component argument in `near-maximal-real-rank-components.md` for these levels. That argument uses only reflection closure of each level and the single-level property of each pure interval. The supremum of pure ratios is finite by `dense-annuli-obstruction.md`. It gives a pure interval $I$ whose component $(u,v)$ has $u<a/4$ and $v\ge b$. Almost every point of $I/4$ has the colour of $I$ and belongs to the same level because $I/4\subset(u,v)$. On $I/4$ the phase function at index $k$ is $R_{k-2}$. The equality of levels gives $R_k=R_{k-2}$ almost everywhere for every $k$.

The intervals $(4^m u,4^m v)$ for $m\in\mathbb Z$ cover the positive reals, since $v>4u$. On each interval all points of the colour of $I$ have the sequence $(R_k)$ almost everywhere. This follows by dividing those points by $4^m$, using the component, and then using the two-periodicity of the sequence. Doubling gives the corresponding common phase rank for the other colour throughout its real support. The common-rank obstruction in `phase-independent-colours-with-binary-ranks.md` now applies.

## A flip near zero

If the flip holds only on $(0,L)$, the functions $c(4^{-k}x)$ stabilize almost everywhere on each compact positive real band and give a global flipping profile in the limit. Indeed two successive functions agree once both intermediate doubling arguments are in $(0,L)$. For each fixed $k$, pass from the original scaling subsequence $N_j$ to $4^{-k}N_j$. The limiting real colour marginal is $c(4^{-k}x)$ by change of variables in the weak limits. Choose a diagonal sequence of these smaller dyadic scales tending to infinity and approximating the first $k$ tests in a countable dense family of continuous tests of the real colour marginal. Its marginal converges to the stabilized profile. Extract the rank model along this sequence. The limiting colour marginal takes values zero and one, so the conditional colour also equals that real profile almost everywhere in phase. This gives the excluded global case. $\square$
