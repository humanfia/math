# Simultaneous collisions with feasible finite windows

**PROVED**

There is a two-colouring with infinitely many opposite-colour pairs at distance two in both orientations. In either orientation and for any finite collection of these pairs, there are arbitrarily large adjacent witnesses whose common reflected endpoint has the same specified colour for every pair in the collection. Either colour can be specified. In each colour, any finite set of the selected anchors can be ordered first in every finite window of that colour. A second colouring has the same properties for one orientation, with infinitely many selected anchors of each parity in both colours. Growing infeasible windows for other anchors occur in both examples.

## The colouring and collisions

Put \(p_i=32^i\) for \(i\ge1\), and start with colour \(A\) on residues \(2,3,5,6\pmod8\) and colour \(B\) on the other residues. Change the values in \(E_A=\{p_i,p_i+4:i\ge1\}\) to \(A\) and those in \(E_B=\{p_i+2:i\ge1\}\) to \(B\). Within colour \(A\) the entire residue \(0\pmod4\) consists of \(E_A\), and within \(B\) the entire residue \(2\pmod4\) consists of \(E_B\).

Use the pairs \((p_i,p_i+2)\) and \((p_i+2,p_i+4)\), of orientations \((A,B)\) and \((B,A)\). If the pair is \((a,a+2)\), the common endpoint is \(z=2y-a=2(y+1)-(a+2)\). The following residues give the stated colours for every index \(i\). Take \(y\) larger than all anchors of any chosen finite collection.

| \(a\) | \(y\bmod32\) | colours at \(y,y+1\) | \(z\bmod32\) | colour at \(z\) |
| --- | ---: | --- | ---: | --- |
| \(p_i\) | 11 | \(A,B\) | 22 | \(A\) |
| \(p_i\) | 14 | \(A,B\) | 28 | \(B\) |
| \(p_i+2\) | 9 | \(B,A\) | 16 | \(B\) |
| \(p_i+2\) | 12 | \(B,A\) | 22 | \(A\) |

All tested witness and endpoint residues avoid \(0,2,4\pmod{32}\), the only residues in which the base colours were changed. For any finite \(F\subset E_A\), a common midpoint is any sufficiently large \(y\equiv11\pmod{32}\). It has colour \(A\), and the reflections from anchors of residue 0 or 4 modulo 32 have residues 22 or 18, both in \(A\). For any finite \(F\subset E_B\), take a sufficiently large midpoint of residue 9 modulo 32. Its reflections have residue 16 and colour \(B\).

## Orders with the selected anchors first

Each exceptional set is AP-free as a set of values. If the last element of an alleged progression belongs to a higher index than the middle element, it exceeds twice the middle element, since \(p_{i+1}>2(p_i+4)\). This is impossible for positive terms. Within \(E_B\) each index supplies one point. Within \(E_A\), the only possible middle and last elements at the same index are \(p_i,p_i+4\), but their first term would have to be \(p_i-4\), outside \(E_A\).

For colour \(A\), compare binary digits of the values from least to most significant, with 0 preceding 1 at the first disagreement. For colour \(B\), compare digits of the values plus 2 by the same rule. In each order the exceptional set is the first residue class modulo 4, since its compared values are divisible by 4. These digit orders are AP-free. In a progression of positive difference \(d\), the first differing digit is at index \(\nu_2(d)\), the exponent of 2 dividing \(d\). The endpoints have the same digit there and the midpoint has the other one.

Reorder the exceptional class of either colour to put any finite selection \(F\) first, in any prescribed order. In an AP meeting multiple residues modulo 4, the deciding digit is one of the first two. This is unaffected by reordering within the exceptional class. An AP lying in one residue class is either in an unchanged class or would lie entirely in an exceptional set, where there are no APs. Thus the order remains AP-free. Its restriction to \(F\cup W\) gives an order with \(F\) first for every finite \(W\) in the colour. In particular, whenever \(f\in F\) and \(f<y\) with \(y,2y-f\in W\setminus F\) in that colour, one has \(2y-f\prec y\). This construction has no bound on the size, diameter or position of \(W\).

## Selected anchors of opposite parities

For the second colouring, begin with residues \(0,1,3,6,7,8,11,12\pmod{16}\) in \(A\) and the rest in \(B\). Put \(p_i=64^i\) for \(i\ge1\). Move \(p_i+4,p_i+15\) to \(A\) and \(p_i+6,p_i+17\) to \(B\), making two pairs at distance two with orientation \((A,B)\). Use these moved points as the selected anchors. For \(y\equiv24\pmod{64}\), \(y,y+1\) have colours \(A,B\) and the reflections from the two types of \(A\) anchors have residues \(44,33\pmod{64}\), both of colour \(A\). For \(y\equiv28\pmod{64}\), the same transition holds and those reflections have residues \(52,41\pmod{64}\), both of colour \(B\). These residues avoid the changed points. The two families of \(y\) are unbounded, so again each finite collection of pairs has simultaneous collisions realizing either colour.

In each colour the moved points form an AP-free set. If the last index of a triple is higher than the middle index, its last value is greater than twice the middle. If the middle and last share an index, their difference is 11 and the required first term lies strictly between that block and all lower blocks. Put the moved points of each colour first, starting with any prescribed finite subset. For the remaining points, read the low four digits in order from least to most significant, using the following residue orders, and compare higher digits as usual within each residue.
\[
\begin{array}{c|rrrrrrrr}
A&7&3&11&1&12&0&8&6\\
B&14&2&10&4&9&5&13&15
\end{array}
\]
In each row, for \(j=0,1,2,3\), each class modulo \(2^j\) is consecutive, and its two classes modulo \(2^{j+1}\) are grouped by the next digit. Thus the order uses a fixed preference at each binary prefix, allowing a different preference for different prefixes. The first differing digit again separates the midpoint from both endpoints for APs of remaining points.

For an AP containing a moved midpoint and a moved endpoint, their residues \(m,f\pmod{16}\) would force the other endpoint to have residue \(2m-f\). In colour \(A\) the possibilities are \(4,15,9,10\), and in \(B\) they are \(6,1,11,12\). None belongs to the baseline residues of the corresponding colour. A triple entirely in the moved sets is excluded by their AP-freeness. Therefore a moved midpoint is before both endpoints, and an ordinary midpoint with two moved endpoints is after them. When just one endpoint is moved, the following are exactly the possible ordinary midpoint and ordinary endpoint pairs of residues. Each endpoint is earlier than its midpoint in the displayed order.

| Colour | Moved endpoint modulo 16 | Ordinary midpoint and other endpoint modulo 16 |
| --- | ---: | --- |
| \(A\) | 4 | \((0,12),(6,8),(8,12)\) |
| \(A\) | 15 | \((0,1),(1,3),(3,7),(8,1),(11,7)\) |
| \(B\) | 6 | \((2,14),(4,2),(5,4),(10,14),(13,4)\) |
| \(B\) | 1 | \((5,9),(13,9),(15,13)\) |

This proves the required AP-free order including the chosen prefix. Finite selections with both anchor parities have simultaneous completions at the arbitrarily large collision midpoints above.

## Bounds on direct chains

In either construction, consider a strictly increasing chain of reflections \(y\mapsto 2y-f\) staying in one colour, with \(f\) always a selected anchor. A step from an ordinary point to another ordinary point cannot preserve the residue modulo 4 in the first construction or modulo 16 in the second. That would require the start to share its residue with a selected anchor in its colour. Thus each such step strictly decreases the residue's rank in the indicated digit order. A step to an exceptional point ends the chain, since two distinct exceptional points as anchor and midpoint have no same-colour completion. There are at most three steps in the first construction and at most eight in the second. These bounds hold for any number of selected anchors.

## Windows with other anchors

The residues \(3\pmod8\) and \(7\pmod8\) remain intact in \(A\) and \(B\) of the first colouring. For the second colouring use \(0\pmod{16}\) and \(5\pmod{16}\). In any such slice \(n=Mm+r\), take anchors 1 and 2 in \(m\) coordinates. For every integer \(P\ge20\), use the window \([P,3P]\) in those coordinates. The four values \(P+4,\ldots,P+7\) and both reflections of each have margins at least 4 inside the window. In an AP-free order let \(y\) be the one of these four values in the early mod-4 class of `interval-order.md`. Choose the anchor whose parity is late for the interval. Then \(2y-f\) has late parity and must follow \(y\), contrary to \(2y-f\prec y\) from the anchor. This gives infeasible windows in both colours when these other anchors are put first. Taking \(P\) through successive powers of 4 gives disjoint windows with growing size. \(\square\)
