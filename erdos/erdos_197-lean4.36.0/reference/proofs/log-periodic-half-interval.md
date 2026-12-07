# No log-periodic half-interval class is permutable

**PROVED**

For every real \(\theta\) and every real \(p>0\), the set
\[
A_\theta=\{n\in\mathbb N:\{\log_2(n)/p-\theta\}<1/2\}
\]
is not permutable. Its complement is \(A_{\theta+1/2}\), so neither class in the proposed partition is permutable.

## Proof

Write \(T=2^p>1\), \(R=2^{p/2}>1\), and \(s_i=2^{p(i+\theta)}\) for integral \(i\). Then \(A_\theta\) contains the consecutive integer intervals \(I_i=[s_i,Rs_i)\cap\mathbb N\), and these intervals exhaust it. Their lengths tend to infinity. In particular, \(A_\theta\) has consecutive anchors \(a,a+1\) with \(a\ge 40\). Fix such a pair. Every integer at distance at least 5 from both real endpoints of one of the defining half-open intervals belongs to the corresponding \(I_i^{\circ}\).

First suppose \(1/p\) is not a half-integer. Choose the integer \(k\ge 0\) with \(|1/p-k|<1/2\). The open intervals \((1,R)\) and \((T^k/2,RT^k/2)\) intersect. In fact their logarithms to base \(T\) are open intervals of length \(1/2\) whose left endpoints differ by \(k-1/p\). Take a positive-length closed interval \([c,d]\) contained in their intersection. For all sufficiently large \(i\), \([cs_i,ds_i]\) contains four consecutive integers. These witnesses are at distance at least 5 from the endpoints of \([s_i,Rs_i)\) since both normalized margins are positive. Both \(2y-a\) and \(2y-a-1\) are at distance at least 5 inside \([s_{i+k},Rs_{i+k})\), because \([2c,2d]\) is strictly inside \((T^k,RT^k)\) and the anchor offsets are fixed. If \(k>0\), the intervals indexed by \(i_0+jk\) satisfy the interval descent. If \(k=0\), the same-interval version gives a contradiction for a sufficiently large \(i\).

Now suppose \(1/p=k+1/2\) for an integer \(k\ge 0\). Then \(Rs_{i+k}=2s_i\). Use four consecutive integers beginning at \(\lceil s_i\rceil+5\). Each satisfies \(5\le y-s_i<9\) and, for large \(i\), lies at least 5 below \(Rs_i\). Both reflected values lie below \(2s_i+18-a\le Rs_{i+k}-22\). They are also at least \(2s_i-a+9\), while the distance \(2s_i-s_{i+k}=(R-1)s_{i+k}\) tends to infinity. Thus for all sufficiently large \(i\) the four witnesses and both reflections have the required margins. Apply the interval descent if \(k>0\) and its same-interval version if \(k=0\).

Finally, the fractional part of \(t-1/2\) is in \([0,1/2)\) exactly when that of \(t\) is in \([1/2,1)\). This proves the assertion for the complementary class, including boundary points.
