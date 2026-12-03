# Relative order of parity classes inside an interval

**PROVED**

Let \(I=[L,U]\cap\mathbb Z\), with \(U-L\ge 8\), have a linear order \(\prec\) without monotone three-term progressions. Put \(I^{\circ}=[L+4,U-4]\cap\mathbb Z\). There are a parity class \(E\) and a residue class \(Q\pmod 4\) contained in \(E\) such that every \(q\in Q\cap I^{\circ}\) precedes every \(z\in I^{\circ}\setminus E\).

## Proof

In every equally spaced ladder of values, the directions of successive comparisons alternate, because the middle of any three consecutive ladder values must be ordered before both neighbours or after both. On the ladder of step 1, this gives a parity class \(E\) whose members precede their adjacent neighbours whenever those neighbours belong to \(I\). Call \(E\) early and the other parity late.

We first prove the parity comparison used below. If \(m-d,m+d\in I\) for positive odd \(d\), their comparison with \(m\) agrees with parity. For \(d=1\) this was just proved. Induct on odd \(d\). The two endpoints must be on the same side of \(m\) in the order. If they are on the wrong side, then in the step-2 ladder from \(m-d\) to \(m+d\), all interior terms lie on the other side of \(m\), by induction. Consequently the first and last comparisons along that ladder have opposite directions. The ladder has \(d\) comparisons, an odd number, so alternation gives the same direction at both ends. This proves the induction. In particular, for an early-parity value \(e\) and a late-parity value \(z\), if \(2e-z\in I\) or \(2z-e\in I\), then \(e\prec z\).

The restriction to members of \(E\), after subtracting their parity representative and dividing by 2, is again an order of an integer interval without monotone three-term progressions. Its early parity corresponds to one class \(Q\pmod 4\) in \(E\). Choose an integer \(b\) in the other mod-4 class of \(E\) at distance at most 2 from \((L+U)/2\). Such an integer lies in \(I\), since \(U-L\ge 8\). If \(q\in Q\cap I^{\circ}\) and \(z\in I^{\circ}\setminus E\), then \(2b-q,2b-z\in I\), because \(|2b-(L+U)|\le 4\). Apply the parity comparison in the divided interval to \(q,b\); the reflection \(2b-q\) has parity \(E\). It gives \(q\prec b\). Apply the comparison in the original interval to \(b,z\), using \(2b-z\), to obtain \(b\prec z\). This proves the assertion.

The step-1 alternation and the parity comparison are the interval results of Sharma, *Enumerating Permutations that Avoid Three Term Arithmetic Progressions*, Electronic Journal of Combinatorics 16 (2009), #R63, Proposition 2.3 and Theorem 2.1. The parity comparison holds in any interval containing the entire reflected triple, even when its width is less than 8. The mod-4 consequence also appears in Lopez et al., Section 5.4.
