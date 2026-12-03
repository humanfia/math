# Comparison across asymptotically geometric runs

**PROVED**

Let $(b_i)_{i\ge0}$ be strictly increasing positive integers with $b_{i+1}/b_i\to R>1$. Colour each $[b_i,b_{i+1})\cap\mathbb N$ by $i\bmod 2$. No such partition has valid enumerations of both colours. The values below $b_0$ may have either colour.

## Comparisons across neighbouring runs of one colour

Work in one colour with a putative AP-free order. In each sufficiently long run $I$, write $P_j(I)$ for the residue modulo $2^j$ obtained by always taking the early parity in the divided coordinates of the preceding residue, starting at $P_0(I)=\mathbb Z$. Fix a depth $k$ and consider only $j\le k$. In the same run the interval-order lemma gives $x\prec z$ if $x\in P_{j+2}(I)$ and $z\in P_j(I)\setminus P_{j+1}(I)$, provided both are at least $8\cdot 2^k$ from the run endpoints. These margins cover rescaling and trimming.

Let $I=[b_i,b_{i+1}-1]$ and $J=[L,U]=[b_{i+2},b_{i+3}-1]$. Put $W=U-L$, $g=L-(b_{i+1}-1)$, and $\eta=\min(R-1,(R-1)^3)/100$. Then $W-g$ and the widths of both runs are eventually larger than $10\eta b_i$. Indeed their leading coefficients relative to $b_i$ are respectively $R(R-1)^2$, $R-1$, and $R^2(R-1)$. Set $s=\lfloor \eta b_i\rfloor$ and use the two integer intervals
\[
I_*=[b_{i+1}-1-2s,b_{i+1}-1-s],\qquad J_*=[L+s,L+2s].
\]
For every pair of points $x,z$ in their union, a common interval of choices of $h$ satisfies $h,2h-x,2h-z\in[L+s,U-s]$. In fact choose $L+2s\le h\le L+3s$. The points $x,z$ range from $L-g-2s$ to $L+2s$. Their reflections belong to $[L+2s,L+g+8s]\subseteq[L+s,U-s]$ for large $i$.

For $j+4\le k$, suppose $x\in P_{j+3}(J)\setminus P_{j+4}(J)$ and $z\in P_j(J)\setminus P_{j+1}(J)$, both in $I_*\cup J_*$. Choose $h$ in that interval of choices and in $P_{j+2}(J)\setminus P_{j+3}(J)$. The interval has length tending to infinity, and the congruence is one residue modulo $2^{j+3}$. Then $2h-x$ belongs to $P_{j+4}(J)$: it shares the first $j+3$ bits of $x$, and its bit at index $j+3$ differs from that of $x$ because $h-x$ is divisible by $2^{j+2}$ but not by $2^{j+3}$. The reflection $2h-z$ belongs to $P_j(J)\setminus P_{j+1}(J)$. Apply the interval-order comparison inside $P_{j+2}(J)$ to get $2h-x\prec h$ and inside $P_j(J)$ to get $h\prec2h-z$. Here $s$ eventually exceeds the required margins. The midpoint rule in the two progressions with midpoint $h$ gives
\[
x\prec h\prec z.
\]
If a reflection equals the midpoint, then its original point equals the midpoint as well, which is excluded by the different bits. Thus both progressions have three distinct terms.

It follows that the early residue choices of $I$ and $J$ agree through every fixed depth for all sufficiently large $i$ of the given colour. Inductively suppose they agree through level $j$, starting with $j=0$. Choose $x\in I_*$ in $P_{j+3}(J)\setminus P_{j+4}(J)$ and $z=x+2^j\in I_*$. These choices are possible using the interior of $I_*$ and perform the preceding comparison. The adjacent comparison in the normalized residue $P_j(I)$ gives the opposite result if the next preferred bits disagree. For alignment through a specified depth one therefore makes the initial depth of the interval comparisons three levels larger. For each fixed depth, consecutive same-colour runs beyond a fixed index share all these choices. Denote the common residues at that depth by $P_j$.

## Comparing across a bounded number of runs

Fix an integer $m\ge0$. For $I$ and $J$ separated by $m$ steps in the sequence of runs of a single colour, every $x\in I\cap P_{5m+2}$ precedes every $z\in J\setminus P_1$ if both have margins at least $8\cdot 2^{5m+6}$ and the runs are sufficiently far out. This is the interval-order comparison for $m=0$. For $m\ge1$, in the upper interval $I_*$ of the source choose $u\in P_{5m}\setminus P_{5m+1}$. In the lower interval of the next same-colour run choose $v\in P_{5m-3}\setminus P_{5m-2}$. The internal comparison at level $5m$ gives $x\prec u$. The comparison across the gap at level $5m-3$ gives $u\prec v$. Since $5m-3=5(m-1)+2$, induction gives $v\prec z$. The induction requires a fixed finite depth and margins. These can be chosen simultaneously for any bounded set of $m$.

## Reflections when the doubling shift is inside a run

First suppose $2\ne R^{2h+1}$ for every integer $h\ge0$. Take the nonnegative even integer $2m$ nearest to $\log_R 2$, giving $|\log_R2-2m|<1$. The real intervals $(1,R)$ and $(R^{2m}/2,R^{2m+1}/2)$ then intersect in positive length. As $b_{i+j}/b_i\to R^j$ for each fixed $j$, for all sufficiently large $i$ there is an interval of source values inside run $i$ whose doubling lies strictly inside run $i+2m$, with length and margins bounded below by a positive constant times $b_i$. Fix consecutive anchors in the colour of run $i$, taking only one parity of $i$. They precede every member of sufficiently far runs. Choose one anchor $f$ of the late parity $\mathbb Z\setminus P_1$. Choose $x$ in the source interval and $P_{5m+2}$. The reflection $z=2x-f$ belongs to the target run and has late parity there. The comparison across $m$ runs gives $x\prec z$ while the earlier anchor forces $z\prec x$.

## Reflections near a drifting boundary

Suppose $2=R^{2h+1}$ and put $a=2h+1$. Fix the parity of $i$ and write $D_i=b_{i+a}-2b_i=o(b_i)$ along those indices. Let $M$ be an integer exceeding $8\cdot 2^{5h+11}$ and $2^{5h+7}$, so that it covers the margins and the residue spacings for up to $h+1$ steps in the preceding comparison.

If $D_i$ is bounded below by $-K$ on an infinite subsequence, choose consecutive anchors in the colour of $i$ with both at least $6M+K$. Choose the late-parity anchor $f$ and $x\in[b_i+M,b_i+2M]\cap P_{5h+2}$. Then $z=2x-f$ is at least $M$ below $b_{i+a}$. Its distance from that boundary is $o(b_i)$, so it lies with the required margins in run $i+a-1=i+2h$. It has late parity. Both values eventually follow the anchors, and the comparison across $h$ runs contradicts the reflection.

Otherwise $D_i\to-\infty$ along the chosen parity. Fix consecutive anchors of the colour of run $i-1$ and use its late-parity anchor $f$. Choose $x\in[b_i-2M,b_i-M-1]\cap P_{5(h+1)+2}$ in run $i-1$. Now $z=2x-f$ lies at least $M$ above $b_{i+a}$ for all sufficiently large $i$, and at distance $o(b_i)$ from it. It belongs to run $i+a$, of the same colour as $i-1$. The comparison across $h+1$ runs gives $x\prec z$, again opposite to the anchored comparison. This proves the claim. $\square$
