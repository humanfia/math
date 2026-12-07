# Extending a comparison through two linked runs

**PROVED**

Take fixed bounded open real intervals inside $(0,\infty)$ and consider their copies dilated by $T^t$ with $T>1$ and $t\to\infty$. Suppose all the corresponding interior integers belong to a set with an AP-free order. For each interval in this family use the early residue $P_j$ through depth $j$ as in `asymptotically-geometric-runs.md`.

Say a finite family of intervals has the following comparison property with depth increment $D\ge2$. For every fixed depth $j$, at sufficiently large turns all the intervals have the same early choices through depth $j+D$. For points in any two of the intervals with a fixed sufficient margin from the endpoints, a point in $P_{j+D}$ precedes a point in $P_j\setminus P_{j+1}$. The margin may depend on the family and on $j$. A single interval has this property with $D=2$. Two families with the property sharing an interval have the property on their union. Also, if $I,K$ belong to one such family and an interval $J$ intersects $2I-K$ in a nonempty open interval, adjoining $J$ preserves the property.

## Unions with an interval in common

The early choices agree through any requested finite depth, since both coincide with the choices of the shared interval. Let $D$ be the larger depth increment of the old families. If $x$ and $z$ lie in different families, choose $v$ in the shared interval and in $P_{j+D}\setminus P_{j+D+1}$ with sufficient margins. The old comparisons at levels $j+D$ and $j$ give $x\prec v\prec z$ for $x\in P_{j+2D}$ and $z\in P_j\setminus P_{j+1}$. The greater increment $2D$ also suffices for comparisons within one of the old families.

## Adding a reflected interval

Choose positive-width windows in $I$ and $J$ such that $2h-x$ lies strictly inside $K$ for every choice of $h,x$ in their closures. Such windows exist by the strict overlap assumption. After dilation all points of the windows and their indicated reflections have margins tending to infinity. Call the windows in the integer scale $I_*,J_*$, omitting bounded endpoint rounding.

First align the early choices of $J$ with the old ones through any fixed depth. Inductively suppose $P_j(J)$ agrees with $P_j$, starting with $j=0$. Choose $h\in I_*\cap(P_{j+D}\setminus P_{j+D+1})$. Choose $x\in J_*$ with $2h-x\in P_{j+2D}$ and $z=x+2^j\in J_*$. The congruence specifies one residue modulo $2^{j+2D}$, so there is room for both points for large $t$. The value $x$ belongs to $P_{j+D+1}$ because $2h-x\equiv h\pmod{2^{j+D}}$ and doubling $h$ makes the bit at index $j+D$ in $x$ agree with the one in $2h-x$. Equivalently, $x$ and $2h-x$ agree modulo $2^{j+D+1}$ since their difference is $2(h-(2h-x))$ and the difference in parentheses is divisible by $2^{j+D}$. The value $z$ belongs to $P_j\setminus P_{j+1}$, as does $2h-z$. The old comparisons give $2h-x\prec h\prec 2h-z$. The progressions with midpoint $h$ then give $x\prec h\prec z$. The two points $x,z$ are consecutive in the divided coordinates of $J\cap P_j$. Therefore the early bit at that node in $J$ is the same as in the old family.

For a comparison from $J$ to the old family, use the same $h$ and $x$ with $2h-x\in P_{j+2D}$. The value $x$ lies in $P_{j+D+1}\setminus P_{j+D+2}$ because $h$ and $2h-x$ first differ at the bit indexed by $j+D$. Thus any $q\in J\cap P_{j+D+3}$ with sufficient margins precedes $x$ by the interval-order lemma in the divided interval for $P_{j+D+1}$. The old comparisons give $2h-x\prec h$ and also $h\prec z$ for any old-family $z$ of $P_j\setminus P_{j+1}$ with sufficient margins. The first forces $x\prec h$, so $q\prec z$.

For a comparison to an arbitrary $z\in J\cap(P_j\setminus P_{j+1})$ with sufficient margins, choose $v\in J_*\cap(P_{j+2}\setminus P_{j+3})$ and $h\in I_*\cap(P_{j+D+2}\setminus P_{j+D+3})$. Then $v\prec z$ within $J$ and $h\prec 2h-v$ by the old comparison at level $j+2$. The progression with midpoint $h$ gives $h\prec v$. If $q$ is an old-family point in $P_{j+2D+2}$ with sufficient margins, the comparison at level $j+D+2$ gives $q\prec h$, hence $q\prec z$.

The progressions used here have distinct values because their midpoint and the reflected points differ at a specified bit. The comparisons hold with increment $2D+3$ and margins from finitely many old comparisons and normalized interval orders. This completes the extension. $\square$

## Application to finite derivations

One can form equivalence classes of run copies by repeatedly joining a run $J$ that meets $2I-K$ in its interior to the class of $I,K$, where $I,K$ are already equivalent runs of the same colour. Each finite derivation of equivalence gives the comparison property for its finitely many involved runs by the preceding arguments. In a finite periodic template one may use these finitely derived links as bridge paths in the cycle criterion. The depths and margins there can be chosen after fixing the finite collection of derivations. In particular, a strict reflection edge between any two equivalent runs gives an incompatible order at every sufficiently large scale.
