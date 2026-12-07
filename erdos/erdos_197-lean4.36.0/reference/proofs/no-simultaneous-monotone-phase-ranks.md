# No simultaneous monotone progression of two real-independent phase ranks

**PROVED**

Use the retained phase factor of `no-wide-window-at-almost-every-angle.md`. Let $B$ be a measurable set of projected phases where both colours have real-independent ranks $R_C(p)$ throughout their respective supports on the connected fibre. For almost every pair $(p_a,p_m)$ with $p_a,p_m,p_t=2p_m-p_a\in B$, the rank triples $(R_C(p_a),R_C(p_m),R_C(p_t))$ cannot both be strictly monotone. Their monotone directions could be chosen separately.

## The projected weights are constant on the two reference fibres

Suppose there is a positive-measure set of pairs producing strict monotonicity in both colours. Fix a generic such pair and its reflected phase. In the progression formula disintegrate over the two independent projected phases. Choose full representatives for $p_a,p_m$ and their affine reflection as the representative for $p_t$. The residual phase coordinates are then $h,k,2k-h$ in the common connected kernel, with $h,k$ independently Haar. The joint progression weights are zero for each colour for almost every choice of anchor real coordinate $a$ and midpoint coordinate $y$ with all three real coordinates positive. Indeed positive product would give a strict monochromatic rank progression. These statements follow by Fubini for almost every projected pair from the progression count formula applied to separated rank bins.

Write $m_C(y)$ and $t_C(z)$ for the averaged weights of colour $C$ on the midpoint and target fibres. If the anchor has positive colour-$C$ weight at real coordinate $a$, then
\[
m_C(y)+t_C(2y-a)\le1
\]
for almost every eligible $y$. For almost every hidden phase $h$ of positive anchor weight, the two reference functions of $k$ have zero product almost everywhere. Each is in $[0,1]$, so their sum is at most one. Their averages are the two stated marginal weights, since doubling of the connected kernel is onto. Almost every $a$ with positive colour weight can be used for this argument.

For each colour take a sequence of such $a$ tending to zero. It exists by the positivity of both colour weights in every wide real band at the projected anchor phase. Local $L^1$ continuity under real translation gives $m_C(y)+t_C(2y)\le1$ almost everywhere. The two colours' weights sum to one, so both inequalities are equalities.

Write $t=t_0$ and put $z=2y$. For any of the fixed colour-0 anchor coordinates used above the inequality and equality give $t(z-a)\le t(z)$ for almost every $z>a$. The colour-1 anchors give the reverse inequality. Each inequality can be iterated through integer multiples of its shift. As shifts of both types tend to zero, for any fixed positive rational shift take integer multiples tending to it. Local $L^1$ translation continuity gives both inequalities at that shift. Consequently $t$ is invariant under all positive rational shifts on its domain up to null sets, so it is constant almost everywhere. This last conclusion follows by continuity of real translation in local $L^1$, followed by Fubini over all positive shifts. Write its value as $b$. The midpoint weight is $1-b$. The wide-band positivity at the target phase gives $0<b<1$.

## Equality in the kernel comparison

Fix a generic eligible real pair $a,y$ and set $z=2y-a$. For almost every hidden phase $h$ at the anchor, at least one colour has positive weight. For that colour the two reference functions have zero product almost everywhere in $k$, and their sum has integral one since the projected reference weights are complementary constants. Hence their sum is identically one almost everywhere and both functions take only values zero and one there. In either colour this gives the identity
\[
P_m(k)+P_t(2k-h)=1
\]
almost everywhere in $(h,k)$, where $P_m,P_t$ are the full colour-0 weights at the midpoint and target real coordinates in their connected fibres. At a generic $k$, the identity and the indicator values force $P_t$ to be almost everywhere constant zero or one, since reflection in $h$ preserves Haar measure. This contradicts its average $b\in(0,1)$. $\square$
