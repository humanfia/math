# Reflection-closed stages of bounded ratio on the positive reals

**PROVED**

There is no measurable two-colouring of $(0,\infty)$ whose colours are each partitioned into countably many measurable stages with the following properties. For some fixed $K<\infty$, each stage is contained up to null sets in an interval $[d,Kd]$ with $d>0$. For almost every pair $x,y$ in a common stage, if $2y-x>0$ has their colour, then $2y-x$ belongs to their stage. The exceptional pairs are measured in two-dimensional Lebesgue measure.

## Pure intervals

Call an open interval pure if it has one colour almost everywhere. If $X,Y$ are bounded positive-measure subsets of one stage $P$, the function
\[
g(z)=\int \mathbf 1_Y(y)\mathbf 1_X(2y-z)\,dy
\]
is continuous by translation continuity in $L^1$. By the hypothesis and Fubini's theorem, almost every positive $z$ with $g(z)>0$ either belongs to $P$ or has the opposite colour. The integral of $g$ is $|X||Y|$.

In any pure interval of the colour of $P$, a positive-measure subset of $P$ in a small subinterval provides a pure subinterval of the stage. Indeed, choose the subinterval $L$ with $2L-L$ inside the pure interval and take $X=Y=P\cap L$. Such an $L$ exists whenever the pure interval meets $P$ in positive measure, by covering it with countably many eligible $L$. Once $P$ contains $(p,q)$ almost everywhere, the same argument with the interval indicators gives all the points of its colour in $(2p-q,2q-p)$ up to a null set. Intersect with the pure interval and repeat. Until either endpoint of the pure interval is reached, each step expands that side by the current length, which is bounded below by the initial length. Thus the stage fills the pure interval. Countability of stages ensures that every nonempty pure interval meets a stage of its colour in positive measure.

Neither colour can be absent almost everywhere near zero or near infinity, since the other would then have a pure interval that no stage can contain. If $(a,b)$ is pure with $b\ge 2a>0$, its stage must also contain almost all points of that colour in the positive part of $2(a,b)-(a,b)$. This includes a neighbourhood of zero, which is incompatible with the lower bound of the stage and with the presence of the colour arbitrarily near zero. Thus every pure interval has endpoint ratio less than two.

There is a pure interval of positive length. Take a positive-measure stage and write $d_0,d_1$ for its essential infimum and supremum. Select positive-measure subsets $X,Y$ sufficiently close to $d_0,d_1$ respectively that $2Y-X$ lies above $d_1$. The positive set of $g$ is nonempty and open, so it supplies an interval of the opposite colour. Write $R>1$ for the supremum of the endpoint ratios of all pure intervals of both colours.

## A component around a pure interval

Fix a pure interval $I=(a,b)$ of colour $C$ and ratio $r=b/a$. Let $P$ be its stage. Let $(u,v)$ be the component containing $I$ of the complement in $(0,\infty)$ of the essential support of $C\setminus P$. The essential support consists of points whose every neighbourhood has positive measure in that set. All colour-$C$ points in $(u,v)$ are in $P$ up to a null set.

Put $\kappa=1/(6K)$. The stage $P$ lies above $a/K$ and below $Ka$ up to null sets, by its multiplicative bound and the inclusion of $I$. In $(a/(6K),a/(2K))$ there must be colour $C$ in positive measure because this interval has ratio three. Its essential support in that interval lies outside $P$. The same reasoning applies to $(2Ka,6Ka)$. It follows that $u\ge\kappa a$ and $v\le 6Ka$. The boundaries are positive and finite, so they belong to the essential support of $C\setminus P$.

The reflection range $(2a-b,2b-a)$, intersected with the positive reals, contains no point of the essential support of $C\setminus P$. This follows from the convolution argument with the interval $I$. The range belongs to the component $(u,v)$, giving
\[
u\le 2a-b,\qquad v\ge 2b-a.
\]
If a point $p$ of the essential support of $P$ lies in $(2a-u,2b-u)$, then $u$ lies strictly inside $2I-p$. The convolution with $Y=I$ and $X$ a small positive-measure subset of $P$ near $p$ is positive on a neighbourhood of $u$. That contradicts the definition of $u$. Hence $(2a-u,2b-u)\cap(u,v)$ has the opposite colour almost everywhere, since neither $P$ nor the other stages of $C$ have positive measure there. The same argument at $v$ gives the opposite colour on $(2a-v,2b-v)\cap(u,v)$.

## Ratios close to the supremum

For $r$ sufficiently close to $R$, we have $2a<u+v<2b$. If $u+v\le2a$, the entire interval $(2a-v,2b-v)$ is in $(u,v)$, up to endpoints. Its ratio exceeds $r$ by $(r-1)v/(2a-v)$, bounded below away from zero as $r\to R$, since $b\le v<2a$. If $u+v\ge2b$, the interval $(2a-u,2b-u)$ is in $(u,v)$ and its ratio exceeds $r$ by $(r-1)u/(2a-u)\ge (r-1)\kappa/2$. Either would exceed the supremum for $r$ sufficiently close to $R$.

Put $h=2a-u$. The opposite-colour pure intervals at the boundaries are now
\[
G=(u,2b-v),\qquad J=(h,v).
\]
Their ratios at most $R$ give $2b-v\le Ru$ and $v\le Rh=2Ra-Ru$. In particular
\[
0\le v-(2b-Ru)\le 2(R-r)a.
\]
It follows using $u\ge\kappa a$ and $h\ge a$ that both boundary intervals have ratios tending to $R$ whenever $r\to R$. The first lies before $I$ and the second after it by the bounds on $u,v$.

If two sequences of pure intervals of the same colour with ratios tending to $R$ share their component $(u,v)$ at each index, their left endpoints have ratio tending to one. To see this, denote the left and right endpoints by $a,b$ and $a',b'$. We have $a'/a\le v/a\le 6K$. The displayed estimate applies to both intervals, giving $|b-b'|/a\to0$. Since both interval ratios tend to $R>0$, this gives $a'/a\to1$.

## Contradiction between components

For a pure interval $I$ of ratio close to $R$, put $\delta(I)=(h-a)/a=1-u/a$. We have $r-1\le\delta(I)\le1-\kappa$. Let $\delta_*$ be the limit as $\varepsilon\downarrow0$ of the infimum of $\delta(I)$ over intervals with ratio greater than $R-\varepsilon$. The infima are monotone as the sets shrink, and $\delta_*\ge R-1>0$. Choose a sequence of intervals with ratios tending to $R$ and $\delta(I)\to\delta_*$. Use the notation above at each index.

The opposite-colour interval $J=(h,v)$ also has ratio tending to $R$. Write $(u',v')$ for its component. Its left pure boundary interval $G'=(u',2v-v')$ has the colour of $I$ and has ratio tending to $R$. Since $\liminf\delta(J)\ge\delta_*$,
\[
\limsup \frac{u'}{a}
=\limsup (1-\delta(J))(1+\delta(I))
\le 1-\delta_*^2<1.
\]
In particular $u'<a$ for large indices, with a fixed relative margin. If $u'>u$ and $G'$ meets or touches $I$, their union up to endpoints fills an interval of ratio at least $b/u'$, which exceeds $R$ for large indices. Otherwise $G'$ lies before $I$ and inside $(u,v)$. Then both intervals belong to the component $(u,v)$ of the same stage, contradicting the necessary limit $u'/a\to 1$ on any subsequence of such indices.

If $u'<u$, the interval $G$ is inside $(u',v')$ and has the colour of $J$. The two intervals share the component $(u',v')$ of that stage. This contradicts the necessary limit $u/h\to 1$, since $u/h\to (1-\delta_*)/(1+\delta_*)<1$. Finally $u'=u$ is impossible because $G,G'$ then overlap in positive length and have opposite colours. All three possibilities are excluded. $\square$
