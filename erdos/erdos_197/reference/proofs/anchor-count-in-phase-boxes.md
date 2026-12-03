# No uniform anchor count for single classes

**PROVED**

For every positive integer \(m\) there is a nonpermutable infinite set \(S\) such that every finite subset of at most \(m\) anchors can be put first in every sufficiently distant finite window in \(S\). The cutoff may depend on the anchors. This is a statement about single classes.

## Simultaneous phases

Take \(d=m\). Construct real numbers \(\alpha_1,\ldots,\alpha_d\in(0,1)\) by listing all nonempty finite words in the alphabet \(\{0,1,2\}^d\), in order of length. Concatenate their coordinates as ternary digits, using the \(i\)-th coordinate for \(\alpha_i\). The resulting orbit
\[
\big(\{3^k\alpha_i\}\big)_{i=1}^d,
\qquad k=0,1,\ldots,
\]
visits every nonempty open box in \((0,1)^d\) infinitely often. Every finite word occurs at arbitrarily late places because it is a prefix of words of arbitrarily large length, and the boxes specified by finite ternary prefixes form a base. In particular \(1,\alpha_1,\ldots,\alpha_d\) are rationally independent. A nontrivial integer relation would put the displayed orbit on the closed set where the corresponding nonzero integer linear combination of the phase coordinates is an integer. This set misses an open box.

Write \(\boldsymbol{\theta}(n)=(\{\alpha_i n\})_i\) and let \(S\) consist of those \(n\) for which all coordinates of \(\boldsymbol{\theta}(n)\) are in \((1/4,3/4)\). Lift \(n\) to the integer vector \((n,\lfloor\alpha_1 n\rfloor,\ldots,\lfloor\alpha_d n\rfloor)\). As in `irrational-rotation-anchors.md`, any AP in \(S\) lifts to a vector AP, because in each coordinate the midpoint discrepancy of the phases is an integer of absolute value less than 1.

## Feasible windows and failure of enumeration

The lifts of at most \(m\) anchors have affine span of dimension at most \(m-1\) in dimension \(d+1\). Take a nonconstant integer affine form vanishing on them. Such a form is obtained by solving the homogeneous rational linear equations on the differences of the lifts and then subtracting the value at one anchor. Rational independence makes the coefficient of \(n\) along the lifted orbit nonzero. Choose its sign positive. The form on a lift equals this positive multiple of \(n\) plus a bounded term, so it is positive for all sufficiently large \(n\). Ordering by the binary digits of the images and breaking ties as in the one-phase argument realizes any AP-free order of the anchors as a prefix in every window beyond the cutoff. This also covers the empty anchor set, for which an ordinary binary-digit order suffices.

Let \(c=(1/2,\ldots,1/2)\) and \(Q=\{x:\|x-c\|_\infty\le1/16\}\). The compact box \(2Q-c\) lies inside the open phase box of \(S\). The orbit is dense there. Hence one can choose a finite set \(F\subset S\) whose phase vectors approximate every point of \(2Q-c\) to within \(1/16\) in maximum norm. Indeed these open balls around phases of points of \(S\) cover \(2Q-c\), and compactness gives a finite subcover.

In a proposed enumeration, choose \(y_0\) with phase in \(Q\) above all values in the finite prefix through \(F\). For \(y\) of phase in \(Q\), choose \(f\in F\) with \(\|2\boldsymbol{\theta}(y)-c-\boldsymbol{\theta}(f)\|_\infty<1/16\). Then \(2\boldsymbol{\theta}(y)-\boldsymbol{\theta}(f)\) lies in \(Q\) and equals the phase of \(2y-f\), since all its coordinates lie strictly between 0 and 1. Inductively this constructs a strictly increasing chain of values in \(S\), all beyond the anchor prefix. Every anchored AP forces the next value in the chain to precede the current one. This gives infinitely descending positions. \(\square\)
