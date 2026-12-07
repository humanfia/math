# Comparing values outside an intact interval

**PROVED**

Let \(V\subseteq\mathbb Z\) have an AP-free order \(\prec\) and contain the integer interval \(J=[A,C]\cap\mathbb Z\). Let \(E\) be the early parity on \(J\) and \(Q\pmod4\) its early residue inside \(E\), as in `interval-order.md`. Given an interval \([P,R]\), suppose
\[
[A,C]\cap[(A+2R)/3,(C+2P)/3]
\tag{1}
\]
contains four consecutive integers. Then for every \(q,z\in V\cap[P,R]\) with \(q\in Q\) and \(z\notin E\), we have \(q\prec z\). The phase on \(J\) can be fixed by specifying \(c\prec c+1\) and \(c\prec c+2\) for a triple of consecutive integers in \(J\). With these comparisons \(E\) is the parity of \(c\) and \(Q\) is its mod-4 class.

## Proof

The four consecutive integers in (1) allow a choice of \(b\) in the mod-4 class of \(E\) other than \(Q\). For any \(x\in[P,R]\), the inequalities in (1) give \(3b-2x\in[A,C]\), and \(2b-x\) is the midpoint of \(b\) and \(3b-2x\). Thus for each of \(x=q,z\), the progression \((b,2b-x,3b-2x)\) lies entirely in \(J\).

For \(x=q\), this progression lies in parity \(E\). In the divided interval obtained by restricting \(J\) to \(E\) and dividing the translated coordinates by 2, its step has odd absolute value because \(q\) and \(b\) have different mod-4 classes. The midpoint \(2b-q\) belongs to \(Q\), so the odd-radius comparison for the divided interval gives \(2b-q\prec b\). Then \((q,b,2b-q)\) gives \(q\prec b\).

For \(x=z\), the progression in \(J\) has odd step and has endpoints of parity \(E\). The odd-radius comparison on \(J\) gives \(b\prec 2b-z\). The progression \((z,b,2b-z)\) gives \(b\prec z\). Combining yields \(q\prec b\prec z\).

For the phase prescription, \(c\prec c+1\) sets the early parity by alternation along \(J\). Then \(c\prec c+2\) fixes the early parity in the divided interval by the same alternation. \(\square\)
