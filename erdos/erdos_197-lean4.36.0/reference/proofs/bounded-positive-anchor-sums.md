# A bound on positive sums of anchor shifts

**PROVED**

Suppose $B\subseteq\mathbb N$ contains consecutive entries $a,a+1$ and its lower asymptotic density is at least $2c/3>0$. There is a positive integer $k_0$ depending only on $c$ such that every sufficiently large integer is a sum of exactly $k_0$ members of $B$, allowing repetitions. This gives the positive paths in Section 4 of `FINAL.md`. There $B$ is the set of positive divided shifts whose last anchor belongs to a specified colour in a fixed progression. Restricting the enumerations to that progression and to its positive tail in the divided coordinate gives consecutive entries of the required colour. The uniform lower proportion $c$ on $[X,3X]$ implies lower asymptotic density at least $2c/3$.

Put $\alpha=c/3$ and choose $n_0\ge0$ minimizing $F(n)=|B\cap[1,n]|-\alpha n$ over nonnegative integers. Such a minimum exists because $F(n)$ tends to infinity. The integer $b=n_0+1$ belongs to $B$, since otherwise $F(b)<F(n_0)$. For every integer $t\ge1$, we have
\[
|B\cap[b+1,b+t]|=F(b+t)-F(b)+\alpha t\ge \alpha t-1+\alpha.
\]
Let $V=((B\cap[b,\infty))-b)+\{0,1\}$. It contains 0 and 1, and $a+b+V\subseteq B+B$. In $[1,t]$ it has at least $\max(1,\alpha t-1)\ge\alpha t/2$ entries.

For a set $U$ of nonnegative integers containing zero define $\sigma(U)=\inf_{t\ge1}|U\cap[1,t]|/t$ over integer $t$. Count $U+V$ in $[1,t]$ by keeping every entry of $U$ and filling gaps from their preceding entries, including 0 before the first gap. A gap of length $g$ contains at least $\sigma(V)g$ members of $U+V$ obtained by translating $V\cap[1,g]$ by its preceding entry of $U$. Hence $1-\sigma(U+V)\le(1-\sigma(U))(1-\sigma(V))$. Choose $h\ge1$ such that $(1-c/6)^h<1/2$. It follows by induction that $\sigma(hV)>1/2$, where $hV$ is the sum of $h$ copies of $V$.

For every integer $t\ge0$, more than half of the $t+1$ entries of $[0,t]$ belong to $hV$. The same is true of the reflection of this set about $t/2$. They intersect, so $t$ is a sum of two members of $hV$. Therefore the $4h$-fold sum of $B$ contains every integer at least $2h(a+b)$. Take $k_0=4h$. $\square$
