# Comparing through two intact progressions

**PROVED**

Let \(V\subseteq\mathbb Z\) have an AP-free order \(\prec\) and contain
\[
I_1=[L_1,U_1]\cap(r+d\mathbb Z),\qquad I_2=[L_2,U_2]\cap(s+e\mathbb Z)
\]
for positive odd steps \(d,e\), with \(L_i,U_i\) the first and last terms of \(I_i\). Assume that \(I_1\cap I_2\) contains six successive terms of step \(\ell=\operatorname{lcm}(d,e)\). Both progressions then have the same early parity \(E\) and the same early class \(Q\pmod 4\) within \(E\), measured in the original integer coordinates.

Let \(q,z\in V\) satisfy \(q\equiv r\pmod d\), \(q\in Q\), \(z\equiv s\pmod e\), and \(z\notin E\). If there is a common point \(b\in I_1\cap I_2\) in \(E\setminus Q\) with \(3b-2q\in I_1\) and \(3b-2z\in I_2\), then \(q\prec b\prec z\). The tested points may be outside the reference progressions.

## Proof

Each progression is an integer interval in its step coordinates. Apply the early-parity and odd-radius comparisons of `interval-order.md` in those coordinates. Because the steps are odd, the parity there corresponds to a parity in the original integers. Within that parity, steps \(2d\) and \(2e\) exchange mod-4 classes, so the early class in the divided coordinates also has a meaning in the original integers.

Write the six common points as \(u,u+\ell,\ldots,u+5\ell\). Use the triple \((u,u+\ell,u+2\ell)\) to compare \(u\) with \(u+\ell\). Its steps in the two progression coordinates, \(\ell/d\) and \(\ell/e\), are odd. In each progression the comparison identifies the early parity, so the two early parities agree. Let \(v\) be the early one of \(u,u+\ell\). The common triple \((v,v+2\ell,v+4\ell)\) lies in that parity, and its steps in the two divided coordinates are again \(\ell/d\) and \(\ell/e\). The comparison of \(v\) and \(v+2\ell\) identifies the same early mod-4 class in both progressions.

Since \(2b-q\) is the midpoint of \(b\) and \(3b-2q\), it belongs to \(I_1\). The triple \((b,2b-q,3b-2q)\) lies in \(E\) and has odd step in the coordinates of step \(2d\), because \(b-q\equiv 2\pmod 4\) and \(d\) is odd. Its midpoint is in \(Q\) and thus precedes \(b\). The triple \((q,b,2b-q)\) forces \(q\prec b\). In \(I_2\), the triple \((b,2b-z,3b-2z)\) has odd step in the coordinates of step \(e\) and its endpoints are in \(E\). Thus \(b\prec 2b-z\). The triple \((z,b,2b-z)\) forces \(b\prec z\).

## Finding a bridge

The common points are a residue class modulo \(\ell\) intersected with \([L_*,U_*]\), where \(L_*=\max(L_1,L_2)\) and \(U_*=\min(U_1,U_2)\). The residues are compatible precisely when \(r\equiv s\pmod{\gcd(d,e)}\). For a particular pair \(q,z\), the second reflections are present at a common point \(b\) precisely when \(L_1\le3b-2q\le U_1\) and \(L_2\le3b-2z\le U_2\). Their respective lattice congruences follow from those of \(b,q,z\).

For a whole comparison band \(K=[P,R]\), a sufficient condition is that
\[
[L_*,U_*]\cap[(L_*+2R)/3,(U_*+2P)/3]
\]
contain four successive common points of step \(\ell\). One has the mod-4 class \(E\setminus Q\) because \(\ell\) is odd. For this point \(b\), every \(x\in K\) satisfies \(L_*\le3b-2x\le U_*\). The chosen point therefore works for all pairs in the stated residue classes. \(\square\)
