# Size bound for a finite anchored obstruction

**PROVED**

Let \(H\ge 1\) and \(n\ge 1\) be integers. Let \(F\subseteq[1,H]\) and let \(W\) be a set of \(n\) distinct positive integers. If
\[
\min W > n2^{n-1}H,
\]
then there is a linear order of \(W\) with no monotone three-term arithmetic progression and with \(2w-f\prec w\) whenever \(w,2w-f\in W\) and \(f\in F\).

## Proof

Write \(W=\{w_1,\ldots,w_n\}\) and regard \(\mathbf w=(w_1,\ldots,w_n)^{\mathsf T}\) as a column vector. Denote the coordinate row vectors by \(e_1,\ldots,e_n\), with \(e_0=0\). Form an integer matrix \(A\) with one row \(2e_j-e_i-e_k\) for each arithmetic progression \(w_i<w_j<w_k\) in \(W\), and one row \(2e_j-e_k\) for each required comparison \(w_k=2w_j-f\prec w_j\). Its product \(A\mathbf w\) has entries in \([0,H]\).

Every square minor of order \(s\) of \(A\) has absolute value at most \(2^s\). In fact, each row is the sum of two rows of the form \(e_u-e_v\), allowing \(v=0\). By multilinearity in the rows, the minor is a sum of \(2^s\) determinants of matrices whose rows are column restrictions of differences of this form. Each such determinant is 0 or \(\pm1\). To see this, induct on the size, taking the empty determinant to be 1. If some row has at most one nonzero entry, expand along it. Otherwise, every row has one 1 and one \(-1\), so the all-ones column lies in the kernel.

If \(A\) has positive rank \(r\), choose \(r\) independent rows and \(r\) columns in which they have an invertible minor \(B\). On these columns solve \(B\delta=b\), where \(b\) is the restriction of \(A\mathbf w\) to the selected rows. Extend \(\delta\) by zero on the other columns. Every cofactor of \(B\) has absolute value at most \(2^{r-1}\), and \(|\det B|\ge 1\). The inverse matrix formula gives \(|\delta_i|\le r2^{r-1}H\le n2^{n-1}H\). Consequently \(\mathbf v=\mathbf w-\delta\) is a positive rational vector. The selected rows annihilate \(\mathbf v\), hence all rows of \(A\) annihilate it. If the rank is zero, take \(\mathbf v=\mathbf w\). Multiplying by a common positive denominator, take every \(v_i\) to be a positive integer.

For any finite set of nonnegative integers, use an order obtained by reading each integer's binary digits from least to most significant and putting digit 0 before digit 1 at the first disagreement. Use enough digits to represent the largest integer. This order avoids monotone arithmetic progressions. For a progression of common difference \(d>0\), the first binary digit at which the three values differ is the one indexed by the exponent of 2 dividing \(d\), with the least significant digit indexed by zero. The endpoints share that digit and the midpoint has the opposite digit, which places the midpoint before both endpoints or after both. Also \(2t\) comes before \(t\) for every positive \(t\) in the comparison, since its digit at that exponent for \(d=t\) is 0 and the digit of \(t\) is 1.

Order the elements of \(W\) first by this binary-digit order on their \(v_i\) values and then, for equal \(v_i\), by the binary-digit order on the corresponding \(w_i\) values. For any progression \(w_i<w_j<w_k\), the equality \(2v_j=v_i+v_k\) implies that the three images are distinct or all equal. In the distinct case the order of the images puts the midpoint at an extreme, and in the equal case the tie-breaking order does so. Each required comparison has \(v_k=2v_j\) with \(v_j>0\), so \(w_k\prec w_j\), as required.

## Scope

In a putative enumeration, any fixed finite set of anchors lies before all but finitely many values. When a window lies beyond those values and above the anchors, its forced comparisons have the form in the theorem. With fixed \(H\), a sequence of infeasible windows having minima tending to infinity must have sizes tending to infinity. The theorem permits the size of a window to grow with its minimum.
