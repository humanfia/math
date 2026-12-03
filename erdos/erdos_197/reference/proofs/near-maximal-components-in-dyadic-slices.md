# Near-maximal real rank components in dyadic slices

**PROVED**

In a rank model, suppose a nonempty positive real interval is pure in one colour on a fixed dyadic residue coset of the phase group. There are pure intervals $I_j=(a_j,b_j)$ in dyadic residue cosets $U_j$, possibly with growing depths. Write $r_j=b_j/a_j$. For each interval and coset, the colour's rank is one binary phase function throughout the interval. Let $(u_j,v_j)$ be the largest open interval containing $I_j$ on which all positive weight of that colour in $U_j$ has this same phase rank, up to null sets. Then
\[
r_j\longrightarrow R,\qquad u_j/a_j\longrightarrow0,\qquad
\liminf_j v_j/a_j\ge 2R,
\]
where $R$ is the supremum of pure interval ratios in all such dyadic slices. In particular $1<R\le2$. For all sufficiently large $j$, $I_j/2$ is pure in the opposite colour on $U_j$. The portion of $2I_j$ inside $(u_j,v_j)$ is also pure in the opposite colour on $U_j$.

## Reflection in a dyadic slice

The assertion $R\le2$ follows from `bohr-annulus-density.md` with the fixed residue as the Bohr condition. In a pure product $I\times U$, the rank is a function $R_I$ of the ordinary $2$-adic residue within $U$. To see this, identify $U$ with $G$ by the affine parametrization of a coset of $2^mG$. The interval constancy and binary phase order conclusions of `binary-limiting-phase-order.md` apply to this group. The function $R_I$ has atomless law. It takes values in a binary order on the subdivisions of $U$. At each typical residue it is essentially continuous, either from this binary description or from the rank pinning argument in `reflections-across-open-kernel-neighbourhoods.md`.

Use any smaller dyadic coset $V\subseteq U$. Let $Q_V$ be the positive weight of the colour of $I$ at ranks different from $R_I$ on $V$. Take the essential support of its real projection, where the projection is weighted by phase Haar measure. Its complement has a component $(u,v)$ containing $I$. There are two reflection rules.

- The interval $(2a-b,2b-a)$, restricted to positive values, lies in the component. At each real anchor in this interval there is an open set of real midpoints and reflected endpoints in $I$. In the residue coset $V$, the four-term rank tests from `reflections-across-open-kernel-neighbourhoods.md` give both signs arbitrarily close to the reference rank at almost every anchor residue. The two reference sites are pure. Their tests pin the anchor rank to $R_I$, for any attainable rank there. The conditional ranks with positive weight are attainable.
- For $t$ a positive finite endpoint of $(u,v)$, each compact subinterval of $(2a-t,2b-t)\cap(u,v)$ has a neighbourhood pure in the opposite colour on some further dyadic coset. Choose a disagreeing attainable anchor with real coordinate close to $t$ from a positive-measure part of $Q_V$ and with a typical residue in $V$. The midpoint of that anchor and every target in the compact subinterval lies in $I$. At the midpoint the colour is pure and at the target any support of that colour has the common phase rank. Choose the two phase bins for a monotone comparison with the disagreeing anchor just as in `reflections-across-open-kernel-neighbourhoods.md`. The target residue coset can be chosen open and inside $V$. The full phase half exists whenever the target and anchor residues have sum divisible by two in the indicated coset. This follows from the fact that doubling on $G$ is an isomorphism onto the parity-zero subgroup, and halves preserve the higher residues as specified by the residue equation. The rank test excludes positive target weight in that colour because the midpoint has weight one. In this application the only required real coordinates are the compact target subinterval and its midpoints inside $I$.

A refinement of the residue coset can only expand the component of $I$. Two pure intervals of the same colour contained in one component on a common coset have the same rank function there. They define the same rank-disagreement support on that coset, so they have the same component there. The same statements hold if the intervals touch the component endpoints, since the tests concern their interiors.

## Controlling refinements of the endpoints

Suppose there is a fixed $\kappa>0$ such that $u\ge\kappa a$ for all sufficiently near-maximal pure intervals on all their dyadic cosets. The first reflection rule gives $u\le2a-b$ and $v\ge2b-a$. If $u+v\ge2b$, including the possibility $v=\infty$, the full interval $(2a-u,2b-u)$ lies in the component up to endpoints. Its compact interior intervals can be made pure on further cosets by the second rule. Its ratio exceeds $r=b/a$ by at least $(r-1)\kappa/2$. This exceeds $R$ when $r$ is close to $R$. The case $u+v\le2a$ likewise gives a ratio improvement bounded away from zero using the full reflection at $v$ and $v\ge b$. If its left endpoint is nonpositive, the positive portion has unbounded pure ratios by interior approximation. Thus $2a<u+v<2b$ for all sufficiently near-maximal intervals and their refinements.

Reflecting at $v$ and at $u$ respectively gives opposite-colour intervals approaching
\[
(u,2b-v),\qquad (2a-u,v)
\]
on further cosets. Taking the supremum of their interior ratios gives
\[
0\le v-(2b-Ru)\le2(R-r)a.
\]
Together with $u\ge\kappa a$ and $v<2b$, this shows that both reflected interval ratios tend to $R$ as $r\to R$. It also shows that any two near-maximal intervals sharing a component have left endpoints with ratio tending to one. Indeed their right endpoints both equal $(v+Ru)/2$ up to errors negligible relative to those right endpoints, and each ratio tends to $R$.

For a pure interval in a coset, define its refined displacement to be $1-u_*/a$, where $u_*$ is the infimum of the left endpoints over all subcosets. Let $\Delta$ be the limiting infimum of these displacements among pure intervals with ratios tending to $R$. Equivalently, take the infimum over ratios greater than $R-\varepsilon$ and let $\varepsilon$ decrease to zero. Choose intervals approaching $R$ with refined displacements approaching $\Delta$. We have $R-1\le\Delta\le1-\kappa$. Refine each chosen coset so its left endpoint is within $o(a)$ of its infimum. Under any further refinement it moves by only $o(a)$. The displayed inequality shows that the right endpoint likewise moves by only $o(a)$.

For these intervals take an interior approximation $J$ of the right reflected interval, pure in the opposite colour in a further coset. Refine again to obtain an interior approximation $G'$ of the left reflected interval using the current endpoints of the original component. Both approximations can have errors $o(a)$ because the original endpoints are stable. On their common coset the normalized left endpoints of $I,G',J$ tend respectively to $1,1-\Delta,1+\Delta$, after division by $a$. The three ratios tend to $R$. Refine the coset to approach the infimum $u'_*$ for the left endpoint of the component of $J$. Its normalized value has, after extraction, a limit $w$ with
\[
0<w\le(1-\Delta)(1+\Delta)<1.
\]
The upper bound follows from the defining minimum of $\Delta$ for near-maximal intervals. The lower bound follows from $\kappa$. Both endpoints of this new component are stable under further refinement by the same estimates. Reflect at its right endpoint to obtain an interior approximation $G''$ of its left reflected interval, pure in the original colour. Now all four pure intervals coexist on the last coset, and the normalized starting point of $G''$ tends to $w$ with its ratio tending to $R$.

If $w<1-\Delta$, then $G'$ and $J$ share the component of $J$ on the last coset. The lower endpoints stay separated from that component's left boundary by a positive fraction of $a$, and $G'$ lies to the left of $J$ since $R(1-\Delta)<1$. Their different normalized left endpoints contradict the shared-component estimate. If $w>1-\Delta$, then $G''$ and $I$ share the component of $I$ on the last coset, since the normalized endpoints of $G''$ tend to $w$ and $Rw$ with $1-\Delta<w<1$. Their left endpoints again contradict the estimate. If $w=1-\Delta$, the opposite-colour intervals $G'$ and $G''$ overlap for all sufficiently late choices. In all cases the assumption of a uniform $\kappa$ fails.

Consequently there is a sequence approaching $R$ with $u/a\to0$. The argument at $v$ excludes $u+v\le2a$ along this sequence. When $v<2b-Ru$, the left reflected interval $(u,2b-v)$ gives ratios greater than $R$ by interior approximation, including when $u=0$. Thus $v\ge2b-Ru$ and the required bound follows.

## Pure intervals at half and double scale

On the sequence just obtained, $I/2$ lies in the component. Suppose the same colour has positive weight there on the coset. At the double point the colour is pure on that coset and both sites have the common binary rank. Except on the measure-zero last binary path, a source residue has later target residues in the coset. This can be tested by finite residue subcosets with positive Haar mass in every $H$-coset because the unit shift projects onto every residue quotient. The independent anchored comparison of `anchored-comparisons-on-phase-cosets.md` forbids a higher target rank with weight one and positive source weight. Thus the half is pure in the opposite colour on the entire slice. For $2I$ within the component, any supported target residue except the measure-zero first binary path has earlier source residues in the pure interval. The same anchored comparison gives the other claim. $\square$
