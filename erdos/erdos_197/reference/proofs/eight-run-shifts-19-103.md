# Two eight-run partitions with acyclic overlap graphs

**PROVED**

Let \(b=(0,1,2,4,6,7,8,11,14)\). For \(D\in\{19,103\}\) and any real \(\phi\), colour \(n\) by the parity of the index \(i\) for which \((D\log_2 n-\phi)\bmod14\in[b_i,b_{i+1})\). Both same-colour doubled-arc graphs are acyclic, and neither colour class is permutable.

## Proof

The doubled-arc shift is \(5\bmod14\) in both cases. Applying the overlap inequalities in `log-periodic-cycle.md` gives the target sets \(\varnothing,\{3\},\{4,6\},\varnothing,\{6\},\{7\},\{0\},\{1,3\}\) in order of arc index. Each edge advances in either \((2,4,6,0)\) or \((5,7,1,3)\).

### From a finite comparison to a drop in positions

Write \(I_{i,t}\) for the integer interval in arc \([b_i+14t,b_{i+1}+14t)\) on the coordinate \(D\log_2 n-\phi\). Suppose its colour admits an AP-free enumeration. Fix two consecutive anchors \(a,a+1\) of that colour with \(a\ge40\), which exist because each run type has unbounded length. Both anchors precede all members of the runs of sufficiently high period because their enumeration positions have finite prefixes. Let \(r_{i,t}\) be the maximum position of the early mod-4 class in the trimmed interval \(I_{i,t}^{\circ}\), as in `interval-order.md`. For large \(t\) every such class is nonempty.

Let \(W\) be a finite set of positive multipliers. Suppose every AP-free order of \(\{0\}\cup W\) with \(0\) first satisfies \(k\prec j\) for some odd \(j\) and positive even \(k\). Suppose some \(X>0\) puts every \(m\in W\) strictly within the prescribed arc of the chosen colour, in the sense that
\[
2^{b_{i_m}+14h_m}<X m^D<2^{b_{i_m+1}+14h_m}.
\tag{1}
\]
These inequalities hold on a closed interval of positive length around \(X\). As the variable \(Y\) varies in this interval, the differences \(d=2^{(\phi+14t)/D}Y^{1/D}\) fill a real interval with length tending to infinity. Every \(md\) is inside the corresponding real run of period \(t+h_m\) with a margin at least a fixed positive multiple of \(2^{14t/D}\) from both ends. For large \(t\), take four consecutive integer differences in this interval. For either anchor \(f\in\{a,a+1\}\), all points \(v_m=f+md\) then belong to \(I_{i_m,t+h_m}^{\circ}\). The induced order of \(f\) and the \(v_m\) is AP-free and has \(f\) first, so the finite comparison gives \(v_k\prec v_j\).

Choose \(f\) so that \(v_k\) has late parity, which depends only on \(f\) because \(k\) is even. With this \(f\) fixed, varying \(d\) over the four consecutive differences lets \(v_j\) attain any residue mod 4 because \(j\) is odd. Choose its residue to be the early mod-4 class of the source run. Every trimmed early mod-4 point of the target run precedes \(v_k\), and \(v_j\) belongs to the source class used to define its maximum. Hence for every sufficiently large \(t\),
\[
r_{i_k,t+h_k}<r_{i_j,t+h_j}.
\tag{2}
\]

### Finite comparisons

In each order below \(0\) is first. The middle value of an arithmetic progression must precede both endpoints or follow both endpoints.

**\(8\prec 9\) on \(\{0,3,4,5,6,8,9,10,11\}\).** The anchored progressions give \(6\prec3\), \(8\prec4\) and \(10\prec5\). From \((3,6,9)\) we get \(6\prec9\). Assume \(9\prec8\). Then \((8,9,10)\) gives \(9\prec10\), and \((9,10,11)\) gives \(11\prec10\). Since \(6\prec9\prec8\), the progression \((6,8,10)\) gives \(10\prec8\), hence \(11\prec8\). Now \((5,8,11)\) yields \(5\prec8\). As \(5\prec8\prec4\), the progression \((4,5,6)\) gives \(5\prec6\). This contradicts \(5\prec6\prec9\prec10\prec5\).

**\(20\prec7\) on \(\{0,6,7,8,10,12,13,16,20,22,26,28,36,44\}\).** The progressions with \(0\) give \(12\prec6\), \(16\prec8\), \(20\prec10\), \(26\prec13\) and \(44\prec22\). Assume \(7\prec20\), so \(7\prec10\). On \((7,10,13)\) this implies \(13\prec10\), and on \((10,13,16)\) the latter implies \(13\prec16\). Then \(26\prec13\prec16\) forces \(6\prec16\) via \((6,16,26)\). Since \(6\prec16\prec8\), the progression \((6,8,10)\) gives \(10\prec8\), and \((8,10,12)\) gives \(10\prec12\).

Now \(20\prec10\prec12\) forces \(20\prec28\) via \((12,20,28)\). The progression \((20,28,36)\) yields \(36\prec28\), and \((28,36,44)\) yields \(36\prec44\). With \(36\prec44\prec22\), the progression \((8,22,36)\) forces \(8\prec22\). From \(16\prec8\prec22\), the progression \((10,16,22)\) forces \(16\prec10\). This contradicts \(10\prec12\prec6\prec16\prec10\).

**\(4\prec3\) on \(\{0,3,4,5,6,7,10\}\).** The anchored progressions give \(6\prec3\) and \(10\prec5\). Assume \(3\prec4\). Then \((3,4,5)\) gives \(5\prec4\) and \((4,5,6)\) gives \(5\prec6\). The progression \((5,6,7)\) now gives \(7\prec6\). Thus \(7\prec6\prec3\prec4\), so \((4,7,10)\) forces \(7\prec10\). Since \(5\prec6\prec3\), the progression \((3,5,7)\) gives \(5\prec7\). This contradicts \(5\prec7\prec10\prec5\).

### Phase and descent checks

Each pair \((L,U)\) below, taken in the order of the listed multipliers, gives the exact integer inequalities \(2^L<X m^D<2^U\). The numbers \(L,U\) are the ends of one arc in the same period. Reducing \(L\) modulo 14 determines its arc index.

| \(D\) | \(X\) | Positive multipliers | Exponent bounds \((L,U)\) in order |
| --- | --- | --- | --- |
| 19 | 3072 | 3, 4, 5, 6, 8, 9, 10, 11 | (39,42), (49,50), (53,56), (60,62), (67,70), (71,72), (74,76), (77,78) |
| 19 | 7 | 6, 7, 8, 10, 12, 13, 16, 20, 22, 26, 28, 36, 44 | (50,53), (56,57), (58,60), (64,67), (70,71), (72,74), (78,81), (84,85), (86,88), (92,95), (92,95), (100,102), (106,109) |
| 103 | 240 | 3, 4, 5, 6, 7, 10 | (170,172), (212,214), (246,249), (274,277), (296,298), (350,351) |
| 103 | 3840 | 3, 4, 5, 6, 7, 10 | (175,176), (217,218), (249,252), (277,280), (301,302), (354,356) |

For \(D=19\) and \(X=3072\), all arcs are odd. The entries for 8 and 9 give \(r_{7,t+4}<r_{1,t+5}\) by (2). The overlap criterion also gives the edge from arc 7 to arc 1 two periods later. Indeed, \([11,14)\) shifted by 19 is \([30,33)\), whose lower endpoint equals the upper endpoint of \([29,30)\), the copy of arc 1 two periods later. The other overlap inequality is strict. The endpoint-contact proof of `log-periodic-cycle.md` therefore gives \(r_{1,t+6}<r_{7,t+4}\). Together the comparisons give \(r_{1,t+6}<r_{1,t+5}\) in every high period. The net displacement is one.

For \(D=19\) and \(X=7\), all arcs are even. Multipliers 7 and 20 both land in arc 0, giving \(r_{0,t+6}<r_{0,t+4}\) by (2). This advances two periods.

For \(D=103\), the row with \(X=240\) uses only even arcs. Multipliers 3 and 4 both land in arc 2, giving \(r_{2,t+15}<r_{2,t+12}\). The row with \(X=3840\) uses only odd arcs. Here both land in arc 5, giving \(r_{5,t+15}<r_{5,t+12}\). Both comparisons advance three periods.

In each colour these inequalities repeat with a positive period displacement and force an infinite strict descent of positive enumeration positions. The scale parameter \(\phi\) was arbitrary. \(\square\)
