# A family with no successive two-progression links after fixed rescaling

**PROVED**

There is a family of two-colourings with independently shifted cuts and isolated changes of colour. In every fixed affine restriction \(n=Mm+r\), with integers \(M\ge1\), \(0\le r<M\), and \(m\ge1\), both colours have arbitrarily wide two-progression comparison bands in \(m\) coordinates. For every fixed finite anchor set, neither colour admits an escaping sequence satisfying the common-bridge and link conditions of `descent-with-two-progressions.md`. The comparison for intervals with separated omissions proves nonpermutability of both colours in every such slice.

## Construction

For integers \(t\ge12\), put \(D_t=2^t\) and define the cuts
\[
a_{3t}=D_t,\qquad a_{3t+1}=\tfrac54 D_t-u_t,\qquad a_{3t+2}=\tfrac{13}8D_t-v_t,
\]
where \(u_t,v_t\) can independently be any integers in \([t^2,t^2+t]\). Give the integers of the run \(R_j=[a_j,a_{j+1})\) the colour of \(j\bmod2\). Within \([89D_t/64,91D_t/64]\), flip any subset of integers separated by at least \(2^{\lfloor t/2\rfloor}\). These changes lie strictly inside \(R_{3t+1}\) because \(t^2+t<D_t/8\) for \(t\ge12\). The initial integers below \(a_{36}\) can be coloured arbitrarily.

The intervals \(R_{3t}\) are intact with widths tending to infinity, and their colours alternate with \(t\). In each fixed affine slice they contain intact intervals in \(m\) of unbounded width in both colours. The multiples of 3 and 5 in each such interval give reference progressions. The central quarter is a comparison band by the bridge calculation in `rescaled-sparse-colouring.md`. The intact runs also supply even-reflection transfers of every finite pattern into the opposite colour, by placing its reflected copy inside a sufficiently long opposite-colour run.

## Confinement of receiving bands

Write \(w_j=a_{j+1}-a_j\) and \(\Delta_j=a_{j+3}-2a_j\). The widths of the three runs at scale \(t\), divided by \(D_t\), tend to \(1/4,3/8,3/8\). In particular, \(w_j\to\infty\) and for all sufficiently large \(j\),
\[
\frac{w_j}{2}<\min(w_{j-1},w_{j+1}).
\]
For the first run the preceding width in the same units tends to \(3/16\), and for the last run the following width tends to \(1/2\). Also \(0\le\Delta_j=O(t^2)\) for \(j=3t,3t+1,3t+2\), using \((t+1)^2+t+1\le2t^2\) to bound \(2u_t-u_{t+1}\) and \(2v_t-v_{t+1}\). Thus \(\Delta_j=o(w_j)\) and \(\Delta_j=o(w_{j+2})\).

Fix an affine slice and a finite anchor set in it. Express the slice, anchors, progressions and bands in the original numerical units. The affine map preserves \(2y-f\), \(3b-2x\) and the endpoint range conditions. Let \(H\) bound the original anchor values. When both reflections have the target residue, the target step in the original units divides the difference of two distinct original anchors, so it is at most \(H\).

The flipped region at scale \(t\) is a positive fraction of \(D_t\) away from the ends of the middle run for all large \(t\), and from the flipped regions at adjacent scales. The minimum separation within the region also tends to infinity. Thus each sufficiently large flipped point is the only point of its new colour within distance \(H\). A monochromatic progression of at least two terms with step at most \(H\) cannot use it. Such a progression meeting a sufficiently late run of its colour stays in that run. Crossing either boundary by a step of size at most \(H\) would put a term in the adjacent run, whose width exceeds \(H\) and whose first and last \(H\) values have its base colour.

Let a band have an incoming link, and take a common bridge candidate \(b\) furnished by its band condition. The second reference progression has step at most \(H\) and contains \(b\). For every \(x\) in the band, \(3b-2x\) lies in the numeric range of this reference, so \(b\ge(2x+1)/3\). As the bands escape, \(b\) is eventually in a sufficiently late run. The second reference then lies in one run \(R_j\) of the band's colour. Using \(b,3b-2x\in[a_j,a_{j+1}]\) gives the containing interval
\[
[a_j-w_j/2,\ a_{j+1}+w_j/2]
\tag{1}
\]
for the band. Keeping \(b\) fixed and varying \(x\) also shows that the band has width at most \(w_j/2\).

By the width inequalities, (1) extends into at most the two adjacent runs. Its colour points all lie in \(R_j\). Indeed, only the middle run at each scale contains flipped points. At scale \(t\), the extension to the right from the first run ends at \(11D_t/8-3u_t/2<89D_t/64\). The extension to the left from the third run begins at \(23D_t/16-3v_t/2>91D_t/64\) for sufficiently large \(t\). Neither extension reaches the flipped points.

## Successive links

In an escaping sequence every sufficiently late band has an incoming link, so all the late bands have the preceding confinement. Consider a link with source \(y\in R_i\) and a target reflection \(z=2y-f\) in the next band. Both points belong to runs of their actual colour. We have
\[
a_{i+3}-(\Delta_i+H)\le z<2a_{i+1}\le a_{i+4}.
\]
For late \(i\), the lower bound is greater than \(a_{i+2}\), since \(\Delta_i+H=o(w_{i+2})\). The same-colour target is therefore in \(R_{i+2}\), within \(\Delta_i+H\) of its right end. Then \(z<a_{i+3}\) gives \(y<a_i+(\Delta_i+H)/2\), close to the left end of its own run.

Consequently an intermediate band confined to \(R_j\) would contain an incoming reflection within \(o(w_j)\) of \(a_{j+1}\) and an outgoing witness within \(o(w_j)\) of \(a_j\). Their difference exceeds \(w_j/2\) at large scales. This contradicts the band's width bound and excludes successive links in the tail of any fixed rescaling.

## Nonpermutability of the colours

In a fixed slice put \(b_j=\lceil(a_j-r)/M\rceil\), so the integer run in the divided coordinates is \([b_j,b_{j+1})\). Its width is \(w_j/M+O(1)\). The shifted difference \(\delta_j=b_{j+3}-2b_j\) equals \((\Delta_j+r)/M+O(1)\), so \(\delta_j=o(b_{j+3}-b_{j+2})\). In fact \(\delta_j\ge-1\) since \((a_{j+3}-r)/M\ge 2(a_j-r)/M\) and \(\lceil 2x\rceil\ge2\lceil x\rceil-1\).

In either colour fix consecutive anchors \(c,c+1\) in the divided coordinates in an intact run of that colour with \(c\ge1300\). For sufficiently late runs of that colour the flipped points in the slice give single omissions separated by at least 1600. The interval \([b_j,b_{j+1}-1]\) with those omissions meets `intervals-with-hole-blocks.md` with \(B=1\), so an early mod-4 class precedes the late parity on the present points trimmed by 400. The four values \(b_j+410,\ldots,b_j+413\) are present in this core. Their reflections using either anchor are at most \(2b_j-474\le b_{j+3}-473\) and within \(|\delta_j|+c+1=o(b_{j+3}-b_{j+2})\) of \(b_{j+3}\). Thus the reflections are in the core of the run indexed by \(j+2\). They miss the possible flipped region, whose distance from the right end is a positive proportion of the run width. The four source points are present for the same reason at the left end.

For a putative AP-free enumeration of the colour, the four values eventually follow the anchors. Choose one in the early mod-4 class and reflect using the anchor that gives late parity in \(R_{j+2}\). The reflection precedes the source and follows all early mod-4 points of the target core. The maximum position in the early class of the trimmed core thus decreases under \(j\mapsto j+2\). The strict decrease along infinitely many runs is impossible. \(\square\)
