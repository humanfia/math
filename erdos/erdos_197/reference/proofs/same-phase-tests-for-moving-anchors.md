# Same-phase rank tests for moving anchors

**PROVED**

Use the joint rank model of `anchored-rank-limits.md`. For a fixed real $s\ge0$, let $x>0$ and $z=2x-s>0$. Fix a colour $C$. For almost every pair $(x,\alpha)$ with
\[
p_C(x,\alpha)>\tfrac12,\qquad p_C(z,\alpha)>\tfrac12,
\]
write $u=r_C(x,\alpha)$ and $v=r_C(z,\alpha)$. Every attainable rank $\rho$ from `small-anchor-phase-supports.md` for colour $C$ at $(s,\alpha)$ satisfies the following implications:
\[
v>u\ \,\Longrightarrow\,\ \rho\ge u,\qquad
v<u\ \,\Longrightarrow\,\ \rho\le u,\qquad
v=u\ \,\Longrightarrow\,\ \rho=u.
\]
In particular, for almost every phase $\alpha$, if colour $C$ has an attainable anchor at $(0,\alpha)$, there is at most one rank value occurring on a set of positive real measure among the same-rank majority doubles of colour $C$ at that phase.

## Tests on a single pair of layers

For almost every real coordinate the law of the rank over the positive-weight phase support of each colour has no atoms. The first argument in `coincident-ranks-at-doubled-layers.md` proves this without the hypothesis $H=G$. In detail, the rank on each fixed phase has countably many real levels up to null sets. If the conditional phase laws at a positive-measure set of real coordinates had atoms, a fixed rational quantile would select one of mass bounded below on a positive-measure subset. The chosen value would have an atomless law on the real subset because the joint rank measure is atomless. Its graph has positive joint measure, so Fubini would give a fixed-phase real section of positive measure with atomless ranks. This contradicts the countable levels. One can use the conditional law of the rank with weight $p_C$, since it has the same null sets as restriction to the positive-weight support. Require both $x$ and $z$ to satisfy this conclusion, which preserves a full-measure set of $x$.

Take two strictly separated rational rank intervals $J_1,J_2$. At a fixed pair of layers let $E$ be the set of phases in which both weights are above one half and the two ranks lie in $J_1,J_2$, respectively. For almost every $\alpha\in E$ there is positive Haar measure of $\xi$ with $\xi,2\xi-\alpha\in E$. Otherwise the set of offending $\alpha$ would have positive Haar measure and hence positive three-term progression count. The latter assertion follows by taking a difference sufficiently near zero and using translation continuity of its indicator in $L^1$. The progression count contradicts the definition of the offending set by Fubini. Each such reflected pair gives the strict rank comparison corresponding to $J_1,J_2$.

For ties, take a rational interval $J$ and let $E$ be the set of phases with both weights above one half and both ranks equal to a value $R(\alpha)\in J$. For almost every $\alpha\in E$ there is positive Haar measure of $\xi$ with $\xi,2\xi-\alpha\in E$ for each of the signs $R(\xi)<R(2\xi-\alpha)$ and $R(\xi)>R(2\xi-\alpha)$. Suppose a positive-measure set $B$ of anchors lacks the first sign. Translation continuity gives a positive measure of four-term progressions $(a,b,c,d)$ all in $B$. Testing the absence of the sign at $a$ with midpoint $b$ gives $R(b)\ge R(c)$. Testing at $d$ with midpoint $c$ gives $R(c)\ge R(b)$. Both applications hold for almost every such progression since the anchor and midpoint in each test are obtained from the start and common difference by an invertible integer change of variables. The two middle phases are also independent Haar coordinates by the change of variables to $(b,c)$. Their ranks cannot tie on a positive-measure set. The same argument with the reverse inequalities proves the assertion for the second sign.

## Passing from one layer to a positive-measure test

The functions $F_J(y,\xi)=\mathbf 1_{\{p_C(y,\xi)>1/2,\ r_C(y,\xi)\in J\}}$ satisfy Lebesgue differentiation in $y$ with values in $L^1(G)$ for almost every $y$, for all rational intervals $J$. This is the differentiation used in `pure-majority-layers-on-dyadic-rays.md`. Require it at both $x$ and $2x-s$. For any two such intervals the overlap
\[
\int_G F_{J_1}(y,\xi) F_{J_2}(2y-s,2\xi-\alpha)\,d\xi
\]
differs from its value at $x$, in mean absolute difference on intervals shrinking to $x$, by a quantity tending to zero uniformly in $\alpha$. Bound the difference by the sum of the first $L^1$ error and twice the second one. The factor two is the Haar density bound for $\xi\mapsto2\xi-\alpha$. Consequently every positive overlap at $x$ is also positive on a positive-measure set of real arguments with both real coordinates still positive. The strict comparisons above therefore give the corresponding tests of `moving-anchor-rank-tests.md` and its extension to a general real anchor coordinate in `small-anchor-phase-supports.md`. In the tie case, separate the strict comparisons inside $J$ using narrower ordered rational bins. At least one such bin pair gives positive overlap for each sign, by countability.

In the case $v>u$, use the first test with $J_1$ shrinking to $u$ below $J_2$ to obtain $\rho\ge u$. In the case $v<u$, the reverse test gives $\rho\le u$. In the tie case both tests keep $\rho$ in the closure of every rational interval about $u$, giving equality. All exceptions in $(x,\alpha)$ are null by Fubini and the countability of the intervals. Applying Fubini at $s=0$ shows that almost every eligible phase has the same attainable anchor rank at every tested tie, up to a null set of real coordinates. $\square$
