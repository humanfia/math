# A colouring with comparison bands and no links at large values

**PROVED**

There is a two-colouring in which both colours supply arbitrarily wide bands with the six common terms and four bridge candidates of the two-progression comparison, and both satisfy finite-pattern transfer by even reflections. For every fixed finite set of anchors, every reflection \(y\mapsto 2y-f\) between such bands starts at a bounded value. Here the odd steps are measured in the original integers.

## Proof

Start with the two colours on residues \(0,1\) and \(2,3\pmod 4\), respectively. For each \(k\ge 3\), put \(N_k=16^k\), \(w_k=4^k\), and colour the whole integer interval \(I_k=[N_k,N_k+w_k]\) in the first colour for even \(k\) and the second for odd \(k\). Keep the starting colours elsewhere.

Each colour has comparison bands of unbounded width. In a painted interval take the multiples of 3 and of 5 as the two references and take \(K=[N_k+3w_k/8,N_k+5w_k/8]\). For \(b\) in \([N_k+7w_k/16,N_k+9w_k/16]\) and \(x\in K\), the value \(3b-2x\) lies in \([N_k+w_k/16,N_k+15w_k/16]\). For all sufficiently large \(k\) this gives enough common points of step 15 within the bridge range, including the margins for rounding the reference endpoints. For any nonempty finite set \(G\) of one colour, take an opposite-colour painted interval with \(w_k>\max G-\min G\). There is an even \(c\) between \(N_k+\max G\) and \(N_k+w_k+\min G\), giving \(c-G\subseteq I_k\). There are infinitely many such \(k\) in each colour.

Consider any monochromatic six-term progression \(x_0,x_1,\ldots,x_5\) of positive odd step \(h\). At most three of \(x_1,\ldots,x_5\) have its colour in the starting colouring, since their residues cycle through all four classes. At least two must therefore lie in painted intervals. Since \(x_1>h\), we have \(x_5=x_1+4h<5x_1\). Successive painted intervals satisfy \(N_{k+1}>5(N_k+w_k)\), so these terms meet at most one painted interval \(I_k\). The two terms there imply \(h\le w_k\). Consequently all six terms lie in \(J_k=[N_k-5w_k,N_k+6w_k]\).

The \(J_k\) are disjoint. In any monochromatic intact odd-step progression with at least six terms, consecutive groups of six overlap, so the entire progression lies in one \(J_k\). Two such progressions sharing even one point must lie in the same \(J_k\). The band condition puts \(3b-2x\) between the reference endpoints for every \(x\) of the band at a common bridge candidate \(b\). Thus \(b,3b-2x\in J_k\). The same inclusion holds for the individual tested points of any bridge comparison. In either case
\[
x=\frac{3b-(3b-2x)}2\in[N_k-12w_k,N_k+12w_k]\subseteq[3N_k/4,5N_k/4]=H_k,
\]
since \(w_k/N_k\le 1/64\).

For every fixed finite nonempty \(F\subseteq\mathbb N\), take \(k\) large enough that \(\max F<N_k/4\). For \(y\in H_k\) and \(f\in F\), we have
\[
5N_k/4<2y-f<3N_{k+1}/4.
\]
Thus \(2y-f\) lies strictly between \(H_k\) and \(H_{k+1}\), outside every eligible comparison band. This excludes the successive links required for the two-progression descent. \(\square\)

The restrictions modulo 4 in `rescaled-sparse-colouring.md` give a descent in each colour in the rescaled coordinates.
