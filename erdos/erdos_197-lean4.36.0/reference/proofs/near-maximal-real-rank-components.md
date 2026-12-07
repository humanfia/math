# Near-maximal pure intervals and their rank components

**PROVED**

Suppose the colour in the rank model of `anchored-rank-limits.md` depends only on the real coordinate. Then either this model is excluded by `phase-independent-colours-with-binary-ranks.md`, or there are pure intervals $I=(a,b)$ with ratios tending to the supremum $R>1$ of all pure interval ratios. For these intervals, the real rank component $(u,v)$ containing $I$, defined below, satisfies
\[
u/a\longrightarrow 0,\qquad \liminf v/a\ge 2R.
\]
The half-interval $(a/2,b/2)$ and the interval $(2a,\min(2b,v))$ are almost everywhere of the opposite colour for all sufficiently late intervals in the sequence.

## Components with a common phase rank

Call an interval pure if one colour fills it up to a null set. If there is no pure interval, fix a phase at which `atomic-measurable-ranks.md` and the single-phase rank limit hold. Suppose a colour $C$ has two distinct positive-measure rank levels. Choose one level $P$ and a density point of $P$. The convolution for $2P-P$ is positive on a neighbourhood of that point, so the neighbourhood avoids the essential support of $C\setminus P$. Let $(u,v)$ be its component in the complement of this support. Since there is another positive-measure level, at least one boundary $t$ of the component is finite and positive and belongs to that support. Choose a short open interval $J$ close to $t$ on the inside of the component such that $2J-t$ lies strictly inside it. The no-pure-interval assumption gives positive measure of $P$ in $J$. There is positive measure of $C\setminus P$ in every neighbourhood of $t$. Reflect points of that other set through $P\cap J$, choosing the neighbourhood small enough that the image stays in $(u,v)$. By reflection closure, the resulting convolution can be positive only off $P$, up to null sets. Its positive set contains an open interval, which is pure in the other colour, a contradiction.

Thus without pure intervals, almost every phase has a single real rank per colour up to null sets. The rank on each colour is then a common function of phase alone. Both real colours have positive measure by `dense-annuli-obstruction.md`, and the common functions have binary order by `binary-ranks-for-real-colour-profiles.md`. This gives the excluded case.

Now take a pure interval $I=(a,b)$ of colour $C$. Its rank on almost every phase is constant in $x$ by the real interval rigidity in `atomic-measurable-ranks.md`. Let $P$ be the set of all real points of colour $C$ whose phase rank function equals this common function almost everywhere. The set is measurable by testing the integral of the absolute difference of the functions. It contains $I$ up to a null set. Reflection closure holds for this $P$. For almost every $x,y\in P$, if $2y-x$ is positive and has colour $C$, then it has the common rank for almost every phase by the single-phase tie rule and Fubini. The component $(u,v)$ for $I$ is the component of the complement of the essential support of $C\setminus P$ containing $I$. The convolution with $I$ shows that the whole open reflection interval $2I-I$, restricted to the positive reals, lies in that component. In particular, $u\le2a-b$ and $v\ge2b-a$.

For a finite positive boundary $t$ of $(u,v)$, the interval $(2a-t,2b-t)\cap(u,v)$ is pure in the opposite colour. If a point of the essential support of $P$ belonged to this open interval, the convolution of $2I$ with a small reflected positive-measure part of $P$ near that point would be positive at $t$ and on a neighbourhood of it. This contradicts the boundary's belonging to the essential support of $C\setminus P$. All the other points of colour $C$ have measure zero inside the component by its definition.

## The near-maximal sequence

Assume that for all pure intervals with ratios sufficiently close to $R$, $u/a$ has a common positive lower bound $\kappa$. For these intervals, $u+v\ge2b$ is impossible near $R$, including the case $v=\infty$. The boundary reflection at $u$ would give the full pure interval $(2a-u,2b-u)$, whose ratio exceeds $b/a$ by at least $(b/a-1)\kappa/2$. Likewise $u+v\le2a$ is impossible. The full reflection from $v$ would improve the ratio by $(b/a-1)v/(2a-v)$, with $v\ge b$. A reflected interval reaching zero would give arbitrarily large ratios. Thus $2a<u+v<2b$. In this case the boundary intervals
\[
G=(u,2b-v),\qquad J=(2a-u,v)
\]
are pure in the opposite colour, and both ratios tend to $R$ when $b/a\to R$. In fact, with $r=b/a$, their ratios at most $R$ give
\[
0\le v-(2b-Ru)\le2(R-r)a.
\]
The positive lower bound on $u/a$ makes the errors negligible relative to both left endpoints. Also $v/a<2R$. Two near-maximal pure intervals in the same component therefore have left endpoint ratio tending to one. The displayed bound applied to both gives a difference of right endpoints of size $o(a)$, and the two ratios tend to the same $R$.

Put $\delta(I)=1-u/a$. Choose a sequence with ratios tending to $R$ and with $\delta(I)$ tending to its smallest asymptotic value $\delta_*$, the limit of the infima over intervals of ratio greater than $R-\varepsilon$ as $\varepsilon$ decreases to zero. We have $R-1\le\delta_*\le1-\kappa$. The opposite interval $J$ is also near-maximal. Denote its component by $(u',v')$ and its left boundary interval by $G'$. Along the sequence,
\[
\limsup u'/a\le(1-\delta_*)(1+\delta_*)<1.
\]
If $u'>u$ and $G'$ meets or touches $I$, their union gives a pure interval of ratio exceeding $R$ since $u'/a$ is bounded away from one. If $u'>u$ and $G'$ ends before $I$, they share the component $(u,v)$ and their left endpoint ratio cannot tend to one. If $u'<u$, then $G$ and $J$ share the component $(u',v')$, while their left endpoint ratio tends to $(1-\delta_*)/(1+\delta_*)<1$. If $u'=u$, $G,G'$ overlap in positive length despite their different colours. This is the boundary argument of `reflection-closed-measurable-stages.md` with the lower bound assumed only near $R$. All cases contradict the assumption, so some near-maximal sequence has $u/a\to0$.

For that sequence, again $u+v\le2a$ would give a ratio improvement from the reflection at $v$. Hence if $v<2b$ and $2b-v>u$, the interval $(u,2b-v)$ is pure in the opposite colour. Its ratio bound gives $v\ge2b-Ru$. When $u=0$, such an interval reaching zero is itself impossible. The bound also holds if $2b-v\le u$ or $v\ge2b$. This proves the claimed lower bound on $v/a$.

Finally `binary-ranks-for-real-colour-profiles.md` excludes same-colour doubles with the same phase rank function on a positive-measure set. The half of $I$ lies inside $(u,v)$ for all sufficiently late intervals. Almost every point there of colour $C$ would have the common rank function and its double in $I$ would have the same function. Thus the half-interval is pure in the opposite colour. The same argument for points of $I$ with their doubles inside $(u,v)$ proves the indicated purity at the double. $\square$
