# A fixed-anchor obstruction using two reflections into a target interval

**PROVED**

Let \(f,g\) be anchors of opposite parity and let \(X,Y,J\) be integer intervals. Write \(J_*\) for \(J\) trimmed by 20 at both ends. Suppose \(X\) has at least 16 consecutive points, \(Y\subseteq J_*\) has at least 8 consecutive points, and \(\max(f,g)<\min X\le\max X<\min Y\). Suppose for every \(x\in X,y\in Y\) that \(2x-f,2x-g,2y-x\) are in \(J_*\). Then no AP-free order of \(\{f,g\}\cup X\cup J\) puts the anchors first.

## Proof

Let \(E,Q\) be the early parity and early mod-4 class of \(J\) from `interval-order.md`. Inside \(J\cap Q\), subtract the representative of \(Q\) and divide by 4. This gives an integer interval. Its early parity and early mod-4 class in those coordinates specify a class \(E'\pmod8\) and a class \(Q'\pmod{16}\) in the original values. Points with original margin 20 in \(J\) belong to the trimmed core in the divided interval when they are in \(Q\). There is room for this comparison since \(J_*\) contains \(Y\).

Choose \(y\in Y\) in \(Q\setminus E'\), which is one class modulo 8. Choose \(x\in X\) with \(z=2y-x\in Q'\), which specifies one residue modulo 16 for \(x\). In the divided interval \(z\prec y\), so the AP \((x,y,z)\) gives \(x\prec y\). For the reverse comparison choose \(h\) from \(f,g\) with late parity in \(J\) and put \(w=2x-h\). Then \(y\in Q\) and \(w\) has late parity in \(J\). Both are trimmed, so \(y\prec w\). The earlier anchor \(h\) gives \(w\prec x\), contradicting \(x\prec y\).

## Application to ratio-\(3/2\) runs

Colour \([(3/2)^j,(3/2)^{j+1})\cap\mathbb N\) by parity of \(j\). Fix consecutive anchors in either colour. For sufficiently large \(P=(3/2)^j\) of that run colour, choose the integer points in \([13P/10,27P/20]\) for \(X\), in \([23P/10,58P/25]\) for \(Y\), and in \([9P/4,27P/8)\) for \(J\). The source \(X\) is in run \(j\) and \(J\) is run \(j+2\). The values \(2x-h\) for either anchor lie between \(13P/5-\max(f,g)\) and \(27P/10\). The values \(2y-x\) lie between \(13P/4\) and \(167P/50\). These are strictly interior ranges in \(J\) with margins growing in \(P\). The lengths and residue conditions above hold at all sufficiently large scales. This gives incompatible windows with the same two anchors and minima tending to infinity, although the coefficient bands of `narrow-rotation-windows.md` are absent in this colouring by the calculation in `DEADENDS.md`. \(\square\)
