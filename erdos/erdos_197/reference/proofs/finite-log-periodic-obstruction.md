# Obstruction for every finite log-periodic run template

**PROVED**

Partition the positive real axis, up to endpoints, into open alternating runs of two colours with a finite even number of types repeated by dilation by $T>1$. Colour the interior integers of sufficiently far runs by their run colour and assign the remaining integers arbitrarily. The two-colour partition does not have AP-free enumerations of both classes.

## Proof

Suppose both classes have such enumerations. Use the comparison equivalence of `doubling-infinite-comparison-components.md`. Its classes are finite, and equivalent runs $I,L$ have neither an interior overlap of $2I$ with $L$ nor a contact $2\inf I=\sup L$. These conclusions only use interior integers of sufficiently large dilations.

Let $R>1$ be the greatest endpoint ratio among the run types. A run with ratio at least two would have an overlap or contact with its own double in the sense above. Thus $R<2$.

Take any run $I=(a,b)$ of ratio $R$. In the numerical sequence of runs of its colour, take the maximal consecutive block of runs equivalent to $I$ containing $I$. The block is finite. Each of its two boundaries is an opposite-colour gap separating a run in the block from a run outside its equivalence class. Write $G=(u,s)$ for the left boundary gap and $J=(v,w)$ for the right one.

We have $v<2a$. Otherwise there is a first run of the block with right endpoint at least $2a$, following $I$ since $b<2a$. If its right endpoint equals $2a$, it gives a forbidden contact. If the endpoint exceeds $2a$ and the left endpoint is less than $2b$, it gives a forbidden overlap. The remaining possibility would place its left endpoint at least at $2b$, with the preceding block run ending below $2a$. The intervening gap would have ratio greater than $R$.

Consider a boundary gap $(p,q)$ of either side. Its starting point satisfies $p<2a$, and $q\le Rp$. The open interval
\[
(2a-p,\ 2b-q)
\]
has endpoint ratio at least $R$. If it contained an interior point $z$ of the colour of $I$, take $x$ in the run just before the gap and $y$ in the run just after, close enough to $p,q$ that $(x+z)/2,(y+z)/2$ both lie in $I$. The reflection rule first joins the run at $z$ using the run at $x$ or $y$ on the block side. It then joins the run on the other side, a contradiction. Thus the interval displayed lies in an opposite-colour run. Its ratio is at most $R$. Equality forces $q=Rp$, and the displayed interval is the entire opposite-colour run with left endpoint $2a-p$ and right endpoint $R(2a-p)$.

It follows that $J=(v,Rv)$ has the opposite-colour partner $Q=(h,Rh)$ with $h=2a-v$. This partner lies strictly before $I$, because $v\ge b=Ra$ gives $Rh\le (2R-R^2)a<a$. The same argument for $G=(u,Ru)$ gives a partner $H=(k,Rk)$ with $k=2a-u$. This partner lies after $I$, since $k>a$ and cannot overlap $I$.

If the same-colour run immediately preceding $Q$ were equivalent to $I$, reflecting it through $I$ would join the run immediately after $J$. Indeed, if the preceding run is $(c,h)$, the reflection range is $(v,2b-c)$, with $2b-c>Rv$ since $c<h$ and $2b=R(v+h)$. Thus the run before $Q$ is outside the block, which implies $h\le u$. In the other direction, if the same-colour run immediately following $H$ were equivalent to $I$, its reflection through $I$ would join the run immediately before $G$. For the following run $(Rk,e)$, the reflection range $(2a-e,2b-Rk)$ strictly contains $u$, since $2a-e<2a-Rk<u$ and $2b-Rk=Ru$. Thus the run after $H$ is outside the block, which implies $k\ge v$. Substituting $k=2a-u$ and $h=2a-v$ gives $u=h$. The two boundary gaps satisfy
\[
u+v=2a.
\]
In particular, a block containing a run of ratio $R$ contains only one such run. Its left endpoint must be the midpoint of the two boundary gap starts, which are fixed by the block.

Among all maximum-ratio runs of both colours choose one minimizing $\delta=(v-a)/a$, with $v$ the start of its right boundary gap. This minimum exists because the gaps of the block scale together with the run under $T$, so there are only finitely many values. We have $0<\delta<1$. The right boundary gap $J=(v,Rv)$ itself has maximum ratio. Let $u'$ be the left boundary gap start for the block of $J$ in the opposite colour. Its relative distance satisfies $(v-u')/v\ge\delta$ by the boundary identity and minimality. Since $v=(1+\delta)a$, this gives $u'\le(1-\delta^2)a<a$.

If $u'>u$, the gap $(u',Ru')$ is a run of the colour of $I$. It lies after $G$ and before $I$ and belongs to the block of $I$. It has ratio $R$, contradicting uniqueness in that block. Equality $u'=u$ is impossible because the gaps have opposite colours. If $u'<u$, then $G$ is a run of the colour of $J$ lying after $(u',Ru')$ and before $J$. It belongs to the block of $J$ and has ratio $R$, again contradicting uniqueness. This exhausts the cases. $\square$
