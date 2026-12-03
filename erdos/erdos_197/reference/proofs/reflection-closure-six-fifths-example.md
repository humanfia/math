# Reflection walks in the exact sixteen-run example

**PROVED**

For the sixteen-run template with scale factor $6/5$ in `tmp/bridge-smt-full-6-5.txt`, neither colour is permutable. Let $i_t$ denote run type $i$ in turn $t$, numbering types from zero. For open intervals $I,J$, measure their overlap by the smaller right endpoint minus the greater left endpoint.

The following overlap values are calculated by substituting the rational endpoints on line 4 of the certificate. A turn $t$ multiplies both endpoints by $(6/5)^t$. If the runs have endpoints $a,b$ and $c,d$, their reflection range has endpoints $2a-d,2b-c$.

| Intervals | Overlap |
| --- | --- |
| $0_0$ and $2(2_0)-2_0$ | $514188/10874998625$ |
| $12_{-1}$ and $2(0_0)-2_0$ | $475588711900531/48362369510216875$ |
| $12_3$ and $2(0_0)$ | $21379806060647722/1209059237755421875$ |
| $15_{-1}$ and $2(1_0)-1_0$ | $45963862561/104454361793125$ |
| $3_0$ and $2(1_0)-15_{-1}$ | $1299920642676/104454361793125$ |
| $1_4$ and $2(3_0)$ | $1028376/10874998625$ |

In the even colour, the first two rows give $0_0$ and $12_{-1}$ in one comparison component. Scaling this link four turns gives $0_4$ and $12_3$ in one comparison component. With the doubling edge in the third row this gives a walk from $0_0$ to $0_4$.

In the odd colour, the fourth and fifth rows link $1_0$ and $3_0$. The last row gives a doubling edge from $3_0$ to $1_4$ and the scaled link gives a walk onward to $3_4$.

For each walk, choose a fixed depth and margins for its finite comparison derivations. At each sufficiently large turn the maximum position in the early residue of the source strictly exceeds that in the corresponding run four turns later. Indeed, the doubling overlap lets an early residue midpoint reflect an old anchor to the late parity of the target. The anchored progression forces the reflection to precede the midpoint. The comparison link puts all early residue points of the next source before that late parity point, exactly as in `cycles-with-run-bridges.md`. Repeating the walk gives an infinite strict decrease of positions. $\square$
