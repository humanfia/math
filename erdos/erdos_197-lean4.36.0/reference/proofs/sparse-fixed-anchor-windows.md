# Logarithmic-size incompatible windows with two fixed anchors

**PROVED**

Fix two positive integer anchors \(f<g\) and \(\varepsilon>0\). There are finite sets \(W\) with \(\min W\to\infty\), \(\max W<(2+\varepsilon)\min W\), and \(|W|=O_\varepsilon(\log\min W)\), for which no AP-free order of \(\{f,g\}\cup W\) puts both anchors first. For the constructed windows even the closure of the initial window comparisons under AP implications and transitivity adds no comparison. In particular, no two successive anchored reflections lie in the window.

## Transferring a comparison to a smaller radius

Suppose \(c,c\pm d,c\pm3d\) are present, where \(d>0\). In an AP-free order the midpoint \(c\) is on the same side of the two endpoints of either symmetric triple. Its side is the same for both triples. If the outer endpoints follow \(c\) and the inner endpoints precede it, the first comparison along the step-\(2d\) ladder \((c-3d,c-d,c+d,c+3d)\) is decreasing in the order and the last one is increasing. They must agree by alternation. Reversing the order gives the same contradiction for the other mismatch. Thus having \(c\prec c\pm 3d\) forces \(c\prec c\pm d\).

## The windows

First work in coordinates with anchors \(0,1\). Choose an integer \(P\ge20\) with \(19/P<\varepsilon\). Put \(T=3^k\) for integers \(k\ge1\) and include two whole progressions, one for each \(u\in\{0,1\}\),
\[
\{u+jT:P\le j\le 2P+18\}.
\]
Let \(j_0\) be the even integer among \(P+1,P+2\), and put \(c_u=u+j_0T\). Also include \(c_u\pm3^i\) for \(0\le i<k\) for each \(u\). This gives at most \(2(P+19)+4k\) points, all between \(PT\) and \((2P+18)T+1\), with these extrema attained.

On the progression for \(u\), use the coefficient \(j\) as the interval coordinate. If its early parity from `interval-order.md` is odd, choose \(j\) from \(P+4,\ldots,P+7\) in the early mod-4 class. Both \(j\) and \(2j\) are in the core trimmed by 4. Since \(2j\) has late parity, the interval comparison gives \(u+jT\prec u+2jT\). The AP with the earlier anchor \(u\) gives the reverse. Thus the early coefficient parity is even in each progression. At the even coefficient \(j_0\) this forces \(c_u\prec c_u\pm T\). The smaller-radius implication at \(3^{k-1},\ldots,1\) gives \(c_u\prec c_u\pm1\). The centres differ by one, so the two conclusions conflict.

For the given anchors apply the affine map \(x\mapsto f+(g-f)x\). It preserves APs, the size bound, and the stated ratio bound. The minima tend to infinity. For fixed anchors bounded by \(H\), an incompatible \(n\)-point window with minimum \(L>2H\) satisfies \(L\le n2^{n-1}H\) by `anchored-window-size.md`, so \(n\ge1+\tfrac12\log_2(L/H)\). There are no APs with two anchors and a window point at this cutoff. The construction attains logarithmic order of growth.

## What the initial comparisons see

In the coordinates with anchors \(0,1\), the maximum \((2P+18)T+1\) is less than \(3PT-2\). An initial comparison \(2y-u\prec y\) in the window could transmit directly by an AP only using \(u\) or \(3y-2u\) as the third point. The former is outside the window and the latter is at least \(3PT-2\). Two initial comparisons could compose only along two consecutive anchored reflections. Starting at a window value, the second reflection is at least \(4PT-3\), beyond the window. This explains why the internal reasoning needs the parity implications even though all the initial comparisons are present.

## Test with the selected collision anchors

In the first colouring of `collision-anchors-and-window-feasibility.md`, two selected anchors of a colour agree modulo 4. The entire affine template then lies in the exceptional residue, whose points of that colour form an AP-free set of values. It cannot contain even an anchored triple from either progression. In the second colouring an analogous argument applies when the pair agrees modulo 16. If the selected anchors have different residues, their difference is odd. Each of the two reference progressions then visits every residue modulo 16 in 16 successive terms, since \(T\) is odd. In colour \(A\) it hits the permanently opposite residue 2, and in colour \(B\) the permanently opposite residue 0. These cases exclude the templates for the selected anchors in both examples. For the other anchors used in the intact affine slices of the same examples, every template point is in the slice and gives an incompatible window. \(\square\)
