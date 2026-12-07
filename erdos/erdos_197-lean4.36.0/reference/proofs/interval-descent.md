# An interval descent using two fixed anchors

**PROVED**

Let \(S\subseteq\mathbb N\) contain two integers \(a,a+1\) and a sequence of finite integer intervals \(I_j=[L_j,U_j]\cap\mathbb Z\) with \(L_j\to\infty\). Write \(I_j^{\circ}=[L_j+4,U_j-4]\cap\mathbb Z\). Suppose that for every sufficiently large \(j\) there are four consecutive integers \(y\) in \(I_j^{\circ}\) such that for each of them
\[
2y-a,\quad 2y-a-1\in I_{j+1}^{\circ}.
\]
Then \(S\) is not permutable.

## Proof

Suppose \(\prec\) is a valid enumeration order, and let \(\operatorname{pos}\) denote the enumeration position. For all sufficiently large \(j\), every element of \(I_j\) is larger than both anchors and comes after both in the order. Indeed, only finitely many values are at or before the later of the two anchor positions. The intervals in the hypothesis have \(U_j-L_j\ge 11\) for these \(j\).

Apply the interval-order lemma to each such \(I_j\), giving the early parity \(E_j\) and the residue class \(Q_j\pmod 4\). Set
\[
r_j=\max\{\operatorname{pos}(q):q\in I_j^{\circ}\cap Q_j\}.
\]
The four consecutive witnesses in \(I_j^{\circ}\) include one \(y\in Q_j\). One of the two reflected values lies outside \(E_{j+1}\), since they are consecutive. Call this value \(z\). The corresponding anchor comes before \(y\), so the progression from anchor to \(y\) to \(z\) forces \(z\prec y\). The interval-order lemma puts every member of \(I_{j+1}^{\circ}\cap Q_{j+1}\) before \(z\). This gives
\[
r_{j+1}<\operatorname{pos}(z)<\operatorname{pos}(y)\le r_j.
\]
The resulting infinite strict descent in the positive integers is impossible.

The same comparison is a contradiction for a single finite interval \(I\) used as both source and target, when the four witnesses exist and the anchors are earlier than all members of \(I\).
