# Rank ties at an affine double force a gap near the anchor

**PROVED**

Let $L$ be a locally compact metrizable abelian group in which doubling is injective with open image. Let $S\subset L$ be measurable and let $R:S\to\mathbb R$ be measurable with atomless rank law under Haar measure restricted to $S$. Suppose for almost every $(x,y)$ with $x,y,2y-x\in S$ the ranks are not strictly monotone. Fix $b\in L$. If a positive-measure set of $x$ satisfies $x,2x-b\in S$ and $R(x)=R(2x-b)$, then $S$ has measure zero in some neighbourhood of $b$ relative to $b+2L$. In particular, when $S$ is the whole group, $R(x)=R(2x-b)$ only on a null set for each $b$.

Choose two disjoint real rank intervals with a positive gap between them. Each must meet the set of ties in a set of positive Haar measure, which is possible by the atomless law. For each interval choose a bounded-measure positive subset $A_i$ of these ties. Translation continuity gives an open neighbourhood $V$ of zero such that for each $d\in V$ and each $i$, the set of $x$ with $x,x+d,x+2d\in A_i$ has positive measure.

For almost every $d$, adjacent ranks in these ladders differ for almost every $x$. This follows from atomlessness and the invertible change from $(x,d)$ to the two consecutive points. The progression rule forces the two signs to alternate on the ladders. Consequently for each $i$ there is positive measure of $x$ giving each sign of $R(x+d)-R(x)$ with $x,x+d\in A_i$. For the second consecutive pair use the translation $x\mapsto x+d$.

Now use $(2x-b,x+d,b+2d)$ as the tested progression. The map from $(x,d)$ to its first two entries preserves null sets under pullback, because doubling identifies Haar measure with a multiple of Haar measure on the open image and the second coordinate is a free translation. The first rank equals $R(x)$ on $A_i$. If $b+2d\in S$, both signs force its rank into the closure of the $i$th rank interval. The intervals have disjoint closures, so $b+2d\notin S$ for almost every $d\in V$. Doubling is an open isomorphism to its image, hence $S$ is null on the indicated neighbourhood $b+2V$. $\square$
