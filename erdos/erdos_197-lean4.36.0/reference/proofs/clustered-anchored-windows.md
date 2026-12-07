# Feasibility in a bounded number of thin bands

**PROVED**

Let a finite anchor set \(F\subseteq[1,H]\) have a prescribed AP-free order. Let a nonempty finite window \(W\) be covered by \(m\) intervals of diameter at most \(D\). If
\[
\min W>\max\{2H,\ m2^{m-1}(H+2D)\},
\]
then \(F\cup W\) has an AP-free order beginning with the prescribed order of \(F\). In particular, with fixed \(F,m\), the conclusion holds eventually along any sequence of such windows with \(\min W\to\infty\) and \(D=o(\min W)\).

## Proof

Assign each point of \(W\) a band containing it. Discard empty bands, keeping the same upper bound \(m\), and let \(p_i\) be the minimum assigned to band \(i\). For a point \(x\) of that band, set \(e(x)=e_i\), its coordinate row vector. For an anchor let \(e(f)=0\). No progression meeting \(W\) can have two anchors, because its greatest value would be at most \(2H\). For every progression \((x,y,z)\) meeting \(W\), put the row \(2e(y)-e(x)-e(z)\) in a matrix \(M\).

For \(\mathbf p=(p_i)_i\), each entry of \(M\mathbf p\) has absolute value at most \(H+2D\). In fact, each window point differs from its band's minimum by a value in \([0,D]\). For an internal AP the discrepancy is the sum of the two endpoint offsets minus twice the midpoint offset, of absolute value at most \(2D\). In a crossing AP the discrepancy is the anchor plus the upper endpoint offset minus twice the midpoint offset. The same determinant argument as in `anchored-window-size.md` applies when band indices repeat. Each row is a sum of two coordinate differences, possibly using zero, so a minor of order \(s\) has absolute value at most \(2^s\).

Choose an invertible minor of order the rank \(r\) of \(M\), and solve for a correction \(\delta\) supported on its columns with \(M\delta=M\mathbf p\). It suffices to solve the square system on the selected rows because those rows span the row space. Each entry of \(\delta\) has absolute value at most \(r2^{r-1}(H+2D)\) by the cofactor bound and the nonzero integer determinant. If \(r=0\), take \(\delta=0\). The vector \(\mathbf p-\delta\) is positive. Clear denominators and map each band to the resulting positive integer and each anchor to zero. All APs satisfy the midpoint identity under this map.

Order the images by their binary digits from least to most significant, with the zero digit first. The endpoints of a nonconstant image progression have the same digit at the first difference from its midpoint. This gives an AP-free comparison for every AP with distinct images. A constant image is either of anchors alone or of window points alone. Within each positive image use the same binary-digit order on the original integers. At image zero use the prescribed AP-free order of \(F\), which now precedes all the positive images. \(\square\)
