# Three-anchor rotation windows without consecutive reflections

**PROVED**

In either irrational-rotation colour of `irrational-rotation-anchors.md`, for every \(\varepsilon>0\) there are three fixed anchors \(F\) and incompatible windows with \(L=\min W\to\infty\) and \(\max W<(2+\varepsilon)L\). The window has no two consecutive anchored reflections and no progression \((f,y,2y-f,3y-2f)\) with \(f\in F\) and the last three terms in \(W\). The construction works inside any nonempty open phase interval.

## Fixing the anchors and the three vertices

Fix a power of two \(q\ge128\) with \(60/q<\varepsilon\), and set \(p=q+1\). Use the choice of anchors \(A,B,C\), the basis \(E_1,E_2\), the phase increments \(b,c\), and \(\beta=-c/b\) from `irrational-rotation-anchors.md`. Choose the phase bounds \(0<b<\eta\) and \(-\eta<c<0\) sufficiently small as specified below. Put \(J=2qp\).

Choose primitive positive vectors \((X,Y)\equiv(q,1)\pmod J\) with \(Y\to\infty\), \(X/Y\to\beta\), and \(|X-\beta Y|\le K/Y\) for a constant \(K\) depending only on \(J\). The consecutive-convergent construction gives this with \(K=(J^2+J)^2\). The coefficient residues \(s,t\pmod J\) for the required vector exist by the determinant \(\pm1\). Choose \(1\le t\le J\). To make \(s\) coprime to \(t\), vary its least positive representative by multiples of \(J\). For each prime divisor of \(t\) coprime to \(J\), the multiplier must avoid one residue. The Chinese remainder theorem gives a choice of multiplier between 0 and \(t-1\). A prime dividing both \(J,t\) already does not divide \(s\) because the target congruence \((q,1)\) is primitive. Thus \(s\le J^2\). The convergent error estimate gives \(|X-\beta Y|\le(J^2+J)/q_j\) and \(q_j\le Y\le(J^2+J)q_j\) for the larger convergent denominator \(q_j\).

Put \(M=pX+qY\). It is divisible by \(2q\) since \(X\equiv q\) and \(Y\equiv1\pmod{2q}\) and \(p\) is odd. Also \(\gcd(Y,2M)=1\), since \(Y\equiv1\pmod{2p}\) and the direction is primitive. Choose \(1\le d\le2M\) and odd positive \(r\) with \(dY+1=rM\), by solving \(dY\equiv M-1\pmod{2M}\). Then \(d\) is odd and \(0<r/d<1/q\), using \(q/d<pX\). In the relative coordinates put
\[
U=C+d(X,Y),\qquad V=pU/q,\qquad Z=C+(d+r)(X,Y).
\]
We have \(U\equiv(q,0)\pmod{2q}\), \(V\equiv B\pmod2\), and \(Z\equiv C\pmod2\). The determinant of \(V-B,Z-B\) is \((dY+1-rM)/q=0\). These are the three lines through \(A,B,C\) joining the corresponding cyclic pairs.

Write \(N=d(XE_1+YE_2)_{\mathrm{horiz}}\). The horizontal displacements of \(U,V,Z\) from \(A\) are \(N+O(1)\), \((p/q)N+O(1)\), and \((1+r/d)N+O(1)\). At \(A\) use direction \(U/q\) in relative coordinates, so the target indices are \(q,p\). At \(B,C\) use positive primitive directions as in the original triangle. The even and odd targets are \(V,Z\) at \(B\) and \(Z,U\) at \(C\). At \(C\), the indices tend to infinity since \(d\to\infty\). Bounded \(d,r\) on a subsequence would give fixed positive integers with \(d=r(p\beta+q)\) by taking limits, impossible since \(\beta\) is irrational. At \(B\), the ratio of the coefficients of \(Z\) and \(V\) tends to \((q/p)(1+1/(p\beta+q))\), which is irrational. Boundedness of either coefficient on a subsequence would bound the other and make the limit rational. Thus both primitive horizontal steps at \(B,C\) are \(o(N)\), and the horizontal step at \(A\) is \(N/q+O(1)\).

For large \(Y\) we have \(X\le(\beta+1)Y\), and
\[
|d(Xb+Yc)|\le 2K\big(p|c|+(p+q)b\big)<2K(2p+q)\eta.
\]
Put \(D=1+2K(2p+q)\). Each vertex phase is within \(2D\eta\) of the phase of \(A\), using \(r/d<1/q\). Choose \(100D\eta\) less than the margin of \(\phi(A)\) to the specified phase interval endpoints. This choice and the anchors can be fixed before choosing \((X,Y)\).

## Trimming the ladders

On each line let \(a\) be the anchor's value and \(t\) the positive integer horizontal step. Take the first coefficient \(P\) such that \(a+Pt\ge3N/4\). Keep coefficients \(P,\ldots,2P+18\) only. Here \(P\ge1\) and \(t\le2N/q\) for large \(N\). Each band has minimum at least \(3N/4\) and its maximum is less than \(3N/2+20t\). Its core trimmed by four steps contains \([9N/10,11N/10]\) intersected with its lattice. In fact the lower core endpoint is less than \(3N/4+5t\) and the upper core endpoint is at least \(3N/2-a+14t\). The even and odd targets and the reflection of the even target about the odd one lie in this core by the displacement bounds. Each retained point has positive horizontal displacement from its anchor at most three times that of either target. Since phase is affine along the line, the phase of every retained point is within \(100D\eta\) of the phase of \(A\). All points of the three bands therefore belong to the specified set.

If the early coefficient parity of a band were odd, choose \(j\in[P+4,P+7]\) in the early mod-4 class. The coefficient \(2j\) is late and in the core. The interval comparison gives \(a+jt\prec a+2jt\), opposite to the anchor's requirement. Thus each band has even coefficient parity early. The odd-radius comparison using the reflected coefficient \(2o-e\) for each even target \(e\) and odd target \(o\) forces \(U\prec V\prec Z\prec U\). The union of the three bands is incompatible.

Its maximum is less than \((3/2+40/q)N\), so it is less than \((2+\varepsilon)L\) because \(L\ge3N/4\). It is also less than \(3L-2\max F\) for large \(N\), since \(q\ge128\). This last inequality prevents both a next same-step rung and a second consecutive anchored reflection. The anchors were fixed before all the bands. \(\square\)

## Bands with separated omissions

The same comparisons hold if each coefficient band \([P,2P+624D]\), with \(D=B+1\), has omitted blocks of at most \(B\) integers and separation at least \(800D\), provided the three target triples with coefficients \(e,o,2o-e\) are retained at margins at least \(200D\). To force even early parity, suppose odd is early and take candidates \(j\) in the early mod-4 class between \(P+200D\) and \(P+212D\). There are at least \(3D\) candidates, and their doubles are in the core. Each of the two lists \((j)\), \((2j)\) meets at most one omitted block by its span and loses at most \(B\) candidates. Some pair survives, so the comparison of `intervals-with-hole-blocks.md` contradicts the anchor's requirement. With even early parity, the odd-distance comparison in that proof compares \(e\) and \(o\) using the retained reflection, giving the cycle. For fixed \(B\), choosing \(q\) larger in the triangle makes the wider band and the stated trims fit, since \(t/N\le2/q\), while all target coefficients are still at horizontal positions \(N+O(N/q)+O(1)\). This conclusion is conditional on retaining the target triples. \(\square\)
