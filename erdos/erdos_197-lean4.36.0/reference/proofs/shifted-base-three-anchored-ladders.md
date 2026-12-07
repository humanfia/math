# Common midpoints without a distant next rung

**PROVED**

Put \(a_t=3^t+t\) for integers \(t\ge0\) and colour \([a_t,a_{t+1})\cap\mathbb N\) by \(t\bmod2\). In either colour every finite anchor set has arbitrarily long intervals of simultaneous midpoints. For every fixed anchor \(f\), there are only finitely many monochromatic ladders \((f,f+d,f+2d,f+3d)\) with \(d>0\).

Fix anchors bounded by \(H\) and take a sufficiently late run of their colour. For every integer \(x\in[4a_t/3,7a_t/5]\), the values \(x,2x-f\) for all the anchors are in that run, since \(a_{t+1}/a_t\to3\) and \(H\) is fixed. For the ladder claim let \(x=f+d\in[a_t,a_{t+1})\) and \(z=3x-2f\). For large \(t\),
\[
a_{t+1}< 3a_t-2f \le z<3a_{t+1}<a_{t+3}.
\]
If \(z\) has the colour of \(x\), then \(z\ge a_{t+2}\). The middle remaining rung \(2x-f=(2z+f)/3\) is then greater than \(a_{t+1}\) and less than \(a_{t+2}\), since \(2a_{t+2}/3>a_{t+1}\) and \(2a_{t+1}<a_{t+2}\) for sufficiently large \(t\). It has the opposite colour.

The sparse two-anchor windows of `sparse-fixed-anchor-windows.md` occur in both colours of this example. Fix two consecutive anchors \(f,f+1\) of a colour. With \(P=90\), the template for \(T=3^k\) lies between \(f+90T\) and \(f+198T+1\). For large \(k\) these endpoints lie strictly between \(a_{k+4}\) and \(a_{k+5}\). Choose \(k+4\) of the anchor's colour. Thus an anchored window can be incompatible when extending its initially forced edges to the next rung is impossible. \(\square\)
