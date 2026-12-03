# A descent across two nearby blocks of omissions

**PROVED**

Put \(T=100/51\) and define the following patterns of half-open real intervals. For each \(t\ge0\), choose either row, multiply its three intervals by \(T^t\), and take their integer points. Let \(S\) be the union of the resulting sets over all \(t\).

| Pattern | First interval | Second interval | Third interval |
| --- | --- | --- | --- |
| A | \([92000,101000)\) | \([101002,102248)\) | \([102250,103000)\) |
| B | \([100000,100750)\) | \([100752,101998)\) | \([102000,112000)\) |

Then \(S\) is not permutable for any sequence of choices. For alternating choices the doubled-arc graph is acyclic. Each sufficiently late row satisfies the width bound of Lemma 3 in `FINAL.md` with the original hole lengths, but fails its separation bound. Merging the two holes makes the width bound fail as well.

## Descent

Suppose \(S\) has an AP-free enumeration. In row \(t\), let \(J_t\) be the intact integer interval from the first column for A or the third column for B. Write \(E_t,Q_t\) for its early parity and early mod-4 class. Let \(K_t=[100450T^t,102550T^t]\). The comparison in `intact-interval-comparison.md` applies to every pair of present values in \(K_t\) for all sufficiently large \(t\). In normalized coordinates \(b/T^t\), values near 100000 for A or 103000 for B are strictly inside the reference interval. For \(x/T^t\in[100450,102550]\), the normalized values of \(3b-2x\) at those respective centres range over \([94900,99100]\) and \([103900,108100]\), also strictly inside the reference intervals. A real interval of positive length around each centre still works. On dilation it contains four consecutive integers satisfying (1) in the intact-interval comparison, since the strict margins also cover the rounding of the interval ends.

Let \(r_t\) be the maximum enumeration position over the present \(Q_t\) points in \(K_t\). They exist in every sufficiently large row, since the integer points of \([100460T^t,100510T^t]\) lie in \(S\cap K_t\) in either pattern. Fix consecutive anchors \(a,a+1\) in \(S\), which exist inside a large intact interval. In the units of row \(t+1\), doubling sends \([100460,100510]\) to
\[
(2/T)[100460,100510]=[512346/5,512601/5].
\]
This closed interval lies strictly within \([100450,102550]\) and the third interval of both patterns. Thus for large \(t\), four consecutive integers \(y\) in the scaled source interval have both reflections \(2y-a,2y-a-1\) present in \(K_{t+1}\). The fixed anchor offsets in row \(t+1\) units tend to zero. Also all these witnesses come after both fixed anchors because their values tend to infinity uniformly and the prefixes ending at the anchors are finite.

Choose \(y\) in \(Q_t\) and the anchor \(f\in\{a,a+1\}\) so that \(z=2y-f\) has late parity in row \(t+1\). The progression \((f,y,z)\) gives \(z\prec y\). The comparison using the intact interval of row \(t+1\) puts all its present \(Q_{t+1}\) points in the band before \(z\), so
\[
r_{t+1}<\operatorname{pos}(z)<\operatorname{pos}(y)\le r_t.
\]
The strict decrease in positive positions for every sufficiently large \(t\) is impossible. The comparisons permit any schedule of A and B.

## Overlap and width checks

For alternating choices the two rows repeat on the logarithmic scale with period \(2\log_2 T\). All real intervals in row \(t\) are within \([92000,112000]T^t\). Since \(112000<2\cdot92000\) and \(2\cdot112000<92000T^2\), doubling can only give an overlap edge to the next row. Label the intervals \(A_0,A_1,A_2\) and \(B_0,B_1,B_2\) from left to right. Comparing the endpoints after multiplying the source by \(51/50\) gives the target lists
\[
\begin{array}{c|cccccc}
\text{Source}& A_0 & A_1 & A_2 & B_0 & B_1 & B_2\\\hline
\text{Targets}&B_0,B_1,B_2&B_2&B_2&A_1,A_2&A_2&\varnothing
\end{array}
\]
using the endpoint-contact rule in `log-periodic-cycle.md`. Every edge advances in \((A_0,B_0,B_1,A_1,A_2,B_2)\). Thus the directed graph has no cycle.

The widths of the two real windows in row units are 11000 and 12000. Each hole has length 2 and the gap between them has length 1246, less than \(800\cdot2\). Merging spans a single hole of length 1250. The band has margin at least 450 from the window ends. On dilation the integer widths, hole lengths and margins differ from the scaled real ones by at most a bounded rounding error. Consequently, with the actual maximal hole length \(B_t\), for large \(t\) the width is above \(500(B_t+1)\), the band margins exceed \(200(B_t+1)\), and the separation is below \(800(B_t+1)\). With the merged length the required width is asymptotic to \(625000T^t\), greater than the actual width. \(\square\)
