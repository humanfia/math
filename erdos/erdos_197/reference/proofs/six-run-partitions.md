# At most six alternating log runs per period cannot give a partition

**PROVED**

In a log-periodic two-colouring whose period comprises at most six positive-length monochromatic arcs of alternating colours, at least one class is not permutable.

## Proof

If only one colour occurs, that class is \(\mathbb N\). In any enumeration of \(\mathbb N\), choose its first term \(a\), then its first later term \(y>a\). The value \(2y-a>y\) cannot have appeared yet, so it completes an increasing progression. Otherwise, the number of alternating arcs is even. Write it as \(m=2,4\), or \(6\).

Use the graph of the log-periodic overlap criterion. For sufficiently small \(\epsilon>0\) it is exactly the graph of open-interval intersections obtained by translating the source arcs by \(1-\epsilon\) instead of 1. Strict intersections remain strict. A contact with translated left endpoint equal to target right endpoint becomes a strict intersection, while one with translated right endpoint equal to target left endpoint moves apart. This can be done simultaneously because modulo the period there are finitely many boundaries. Choose \(\epsilon\) also to avoid coincidences of shifted and original boundaries. Reduce \(1-\epsilon\) modulo the period to a shift \(s\in(0,p)\).

Index all arc boundaries on the line by \(b_i\), with \(b_{i+m}=b_i+p\). Let \(q_i\) be the index with \(b_{q_i}<b_i+s<b_{q_i+1}\), and put \(h_i=q_i-i\). Then \(h_i\) is periodic modulo \(m\). The translated arc of index \(i\) intersects exactly the arcs indexed \(q_i,\ldots,q_{i+1}\). One has \(q_i\ge i\), \(q_{i+1}\le i+m\), and \(q_{i+1}\ge q_i\).

Suppose the graph has no cycle. A self-loop would result from \(q_i=i\) or \(q_{i+1}=i+m\). Thus \(1\le h_i\le m-2\) for every \(i\). This is impossible for \(m=2\). For \(m=4\) it gives \(q_i\le i+2\le q_{i+1}\), so every \(i\) has an edge to \(i+2\), a cycle.

For \(m=6\), call \(h_i\) low if it is at most 2 and high if it is at least 3. There is an edge \(i\to i+2\) exactly when \(h_i\) is low, and an edge \(i\to i+4\) exactly when \(h_{i+1}\) is high. A low \(h_i\) and high \(h_{i+3}\) would therefore give the two-cycle \(i\to i+2\to i\) modulo 6. It follows that the low or high status is invariant under adding 3. The statuses cannot all be low, since the step-2 edges would give a cycle, or all high, since the step-4 edges would do the same. Choose a transition from high \(h_i\) to low \(h_{i+1}\). Since \(q_{i+1}\ge q_i\), one has \(h_{i+1}\ge h_i-1\). Thus \((h_i,h_{i+1})=(3,2)\), and the same holds at \((i+3,i+4)\). This gives
\[
q_i=q_{i+1}=i+3,\qquad q_{i+3}=q_{i+4}=i+6.
\]
Hence the translated arc \(i\) lies strictly inside arc \(i+3\) and the translated arc \(i+3\) lies strictly inside arc \(i+6\). The first containment makes arc \(i\) shorter than arc \(i+3\), and the second makes arc \(i+3\) shorter than its period-translated counterpart \(i+6\) of length equal to that of arc \(i\). This is impossible.

The graph must therefore have a directed cycle, and the overlap criterion applies.
