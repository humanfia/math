# An eight-run partition ruled out by the five-multiplier comparison

**PROVED**

Put \(b=(0,1,2,4,6,7,8,11,14)\). Colour \(n\) by the parity of the index \(i\) such that the residue of \(47\log_2 n\) modulo 14 belongs to \([b_i,b_{i+1})\). Both colour graphs of doubled-arc overlap are acyclic, but the odd-indexed colour is not permutable. The same holds if a fixed real phase is subtracted from \(47\log_2 n\) in the colouring.

## Proof

In these units the doubled-arc shift is 47, which is 5 modulo 14. Shifting each of the eight listed arcs by 5 and including the left-to-right endpoint contacts from the overlap criterion gives the following outgoing neighbours. The rows list the arcs in cyclic order.

| Source | Targets |
| --- | --- |
| 0 | none |
| 1 | 3 |
| 2 | 4, 6 |
| 3 | none |
| 4 | 6 |
| 5 | 7 |
| 6 | 0 |
| 7 | 1, 3 |

Every edge points forward in one of the two lists \((2,4,6,0)\) and \((5,7,1,3)\). The graphs have no cycle.

In contrast, take the phase of \(47\log_2 d\), adjusted by the chosen fixed phase, near \(8/3\) in period \(t\). At exactly that position, the log coordinates of the five multipliers are as follows.

| Multiplier | Run type | Period |
| --- | --- | --- |
| 2 | 5 | \(t+3\) |
| 3 | 5 | \(t+5\) |
| 4 | 7 | \(t+6\) |
| 5 | 7 | \(t+7\) |
| 6 | 7 | \(t+8\) |

For the powers of 2, add 47 or 94 to \(8/3\). For multiplier 3, the inequalities \(2^{223}<3^{141}<2^{226}\) put \(8/3+47\log_2 3\) strictly between 77 and 78. Adding 47 puts multiplier 6 between 124 and 125, in the interior of type 7 in period \(t+8\). For multiplier 5, use \(2^{319}<5^{141}<2^{328}\), which puts its coordinate strictly between 109 and 112. The power inequalities are direct integer comparisons. One can also deduce them from \(3^{12}>2^{19}\), \(3^5<2^8\), \(5^7>2^{16}\), and \(5^{31}<2^{72}\) by comparing the resulting rational bounds on the logarithms.

These are strict containments of all five values in their respective open log intervals, so a fixed positive-width phase interval about \(8/3\) works. In period \(t\) this gives an interval of positive real differences \(d\) with length tending to infinity and with the numerical values \(md\) at distances tending to infinity from the endpoints of their runs. Take a slightly smaller phase interval to make the distances uniform over it. Pick four consecutive integer differences there. Adding either member of a fixed consecutive pair of anchors in the odd colour still puts all values in their respective trimmed runs for large \(t\). The five-multiplier comparison now gives
\[
r(I_{7,t+8})<r(I_{7,t+7})
\]
for every sufficiently large \(t\), contradicting an infinite descent in positions. The phase affects only the common scale of these runs.
