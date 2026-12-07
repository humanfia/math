# The strict-overlap obstruction with a growing number of omissions

**PROVED**

Let \(p>0\). Fix \(\theta\) and put \(s_i=2^{p(i+\theta)}\), \(R=2^{p/2}\), \(I_i=[s_i,Rs_i)\cap\mathbb N\). Suppose an arbitrary set \(S\subseteq\mathbb N\) satisfies
\[
h_i=|I_i\setminus S|,\qquad h_i\log(h_i+1)=o(\log s_i)\qquad(i\longrightarrow\infty).
\]
If \(1/p\) is not a half-integer, then \(S\) is not permutable. If \(1/p\) is a half-integer, the same conclusion holds under the stronger assumption that \(h_i\) is bounded.

## Proof

For each \(i\), we may discard additional points of \(S\cap I_i\) as follows. If \(h_i=0\), take \(B_i=1\) and leave the run unchanged. Otherwise put \(M_i=4000(h_i+1)\). The list of positive differences between consecutive omitted values has length \(h_i-1\). Thus one of the \(h_i\) disjoint ranges \([M_i^j,M_i^{j+1})\), \(0\le j<h_i\), contains none of these differences. Partition the omitted values into groups by joining consecutive ones at distance less than \(M_i^j\). Replace each group by its entire integer interval. Each such interval has length at most \(B_i=h_iM_i^j\), and consecutive intervals are separated by at least \(M_i^{j+1}\ge800(B_i+1)\). The total number of values discarded is at most \(h_i B_i\), including the originally missing values. By the assumed growth condition, \(\log(B_i+1)=o(\log s_i)\) and \(h_i B_i=o(s_i)\). For the first estimate, use \(j<h_i\) and \(\log M_i=O(\log(h_i+1))\) when \(h_i\ge1\). For the second, \(\log(h_iB_i+1)=o(\log s_i)\), so \(h_iB_i\le s_i^{1/2}\) for all sufficiently large \(i\).

Restrict any putative valid enumeration of \(S\) to the infinite union of these retained runs. The union contains consecutive anchors \(a,a+1\) because each sufficiently far run has width comparable to \(s_i\) and only \(o(s_i)\) omitted values. Fix a pair. All sufficiently far runs come after it. Apply the comparison for separated blocks of omissions. Its width condition is met for far runs because \(B_i=o(s_i)\). On each run \(I_i\) let \(r_i\) be the maximum position of its present early mod-4 points at margins at least \(200(B_i+1)\). This maximum exists since both the number of omissions and the margins are \(o(s_i)\).

If \(1/p\) is not a half-integer, choose \(k\ge0\) with \(|1/p-k|<1/2\). The open interval \((1,R)\cap(2^{kp}/2,R2^{kp}/2)\) is nonempty. Fix a closed interval of positive length inside it. Multiplying by \(s_i\) gives a numerical window of length comparable to \(s_i\), such that every witness \(y\) is at distance comparable to \(s_i\) inside the source run and both reflected targets \(2y-a,2y-a-1\) are also at such margins in run \(I_{i+k}\) for all sufficiently large \(i\). These distances exceed the margins for the comparisons in the two runs, since \(s_{i+k}=2^{kp}s_i\) and \(B_i=o(s_i)\).

Take the anchor \(f\) of late parity in the target, and consider the witnesses \(y\) in the source's early mod-4 class. There are at least a fixed positive multiple of \(s_i\) such witnesses for large \(i\). Omitted values in the source exclude \(o(s_i)\) of them, and omitted values in the target exclude \(o(s_i)\) as well, using injectivity of \(y\mapsto 2y-f\). Thus some \(y\) and its late-parity reflection \(z=2y-f\) are both retained. The anchor forces \(z\prec y\), and the target comparison gives \(r_{i+k}<r_i\). For \(k=0\) this contradicts itself. For \(k>0\) it yields an infinite descent.

If \(1/p=k+1/2\), then \(Rs_{i+k}=2s_i\). Since \(h_i\) is bounded, choose constant bounds \(M\) on the trim margins and \(K\) on the total number of omissions per retained run. Use the \(8K+4\) consecutive witness integers beginning at \(\lceil s_i\rceil+M+1\). Choose the fixed adjacent anchors with \(a>3M+16K+12\), which is possible in a sufficiently far retained run. Both reflections are then more than \(M\) below \(Rs_{i+k}\), and for large \(i\) they are more than \(M+1\) above \(s_{i+k}\). The witness window lies inside the trimmed source. There are at least \(2K+1\) witnesses in the early mod-4 class, and at most \(2K\) are lost to omissions on either side after choosing the target's late parity. This again gives \(r_{i+k}<r_i\), with the same contradiction.
