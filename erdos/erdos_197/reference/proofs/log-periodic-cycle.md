# An overlap criterion for log-periodic colourings

**PROVED**

Fix real endpoints \(b_0<b_1<\cdots<b_m=b_0+p\), where \(p>0\). Repeat the half-open arcs \([b_i,b_{i+1})\) with period \(p\), and colour each positive integer by the colour of the arc containing its base-2 logarithm. Use a graph on the arc types \(0,\ldots,m-1\). Include a directed edge \(i\to j\) if the two arcs have the same colour and there is an integer \(d\) with
\[
b_i+1\le b_{j+1}+dp,\qquad b_j+dp<b_{i+1}+1.
\tag{1}
\]
If there is a directed cycle, its colour class is not permutable.

## Proof

Suppose the colour class of a directed cycle has a valid enumeration. Denote the run of type \(i\) in period \(t\) by
\[
I_{i,t}=[2^{b_i+tp},2^{b_{i+1}+tp})\cap\mathbb N.
\]
Fix consecutive anchors \(a,a+1\) in the class with \(a\ge40\), which exist because each run type has lengths tending to infinity. In all sufficiently far runs, the anchors precede the whole run. For each such run \(I\), let \(r(I)\) be the maximum enumeration position in the early mod-4 class within \(I^{\circ}\) given by the interval-order lemma.

Fix an edge and its integer \(d\). For copies \(I=I_{i,t}\), \(J=I_{j,t+d}\), put \(s=2^{b_i+tp}\), \(u=2^{b_{i+1}+tp}\), \(v=2^{b_j+(t+d)p}\) and \(w=2^{b_{j+1}+(t+d)p}\). When both inequalities in (1) are strict, \((s,u)\cap(v/2,w/2)\) has length a fixed positive multiple of \(2^{tp}\). Inside it choose four consecutive integers \(y\), with distances from all its endpoints tending to infinity as \(t\to\infty\). Then \(y\in I^\circ\) and \(2y-a,2y-a-1\in J^\circ\) for large \(t\). When equality holds in the first inequality, \(2s=w\). The four consecutive integers starting at \(\lceil s\rceil+5\) are at least 5 inside the real endpoints of \(I\) for large \(t\). Their reflected values are below \(w-22\) and at least 5 above \(v\) for large \(t\). These witnesses again belong to the trimmed intervals. By the comparison in the interval-descent proof, \(r(J)<r(I)\) for all sufficiently large \(t\).

The target real arc is either the same run as the source or lies strictly above it. Indeed, if it lay entirely below, its right endpoint would be no greater than the left endpoint of the source, which is strictly below the left endpoint of the source plus 1 in (1). Follow a fixed directed cycle, choosing one integer \(d\) per edge and lifting it to real runs. Every step therefore stays at the same run or advances in run order. If any step stays at the same run, the comparison \(r(I)<r(I)\) is already a contradiction. Otherwise the lift ends at a strictly later copy of the first type, so the sum of the chosen period increments is positive. Start far enough out that all comparisons hold and repeat the lifted cycle. This gives an infinite strict decrease of \(r(I)\), which is impossible.
