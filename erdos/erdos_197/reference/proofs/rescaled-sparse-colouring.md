# Rescaled descent in the sparse colouring

**PROVED**

Both colours of the sparse colouring in `colouring-without-linked-comparison-bands.md` are nonpermutable. In each colour a restriction to one residue modulo 4 satisfies the two-progression descent after rescaling.

## Proof

For the first colour take \(r=0\), and for the second take \(r=2\). Work in the coordinates \(n=4m+r\) with \(m\ge1\), retaining \(m\) exactly when \(n\) has the chosen colour. If the original colour had an AP-free enumeration, restricting it to this infinite slice and rescaling would give an AP-free enumeration of the retained \(m\), since the affine map preserves progressions and the restriction has order type \(\omega\).

For every integer \(t\ge12\), put \(D=2^t\) and take the integer interval \([L,L+w]=[3D/2,7D/4]\) in \(m\) coordinates, where \(w=D/4\). Its original values lie in \([6D+r,7D+r]\), strictly between \((65/64)2^{t+2}\) and \(2^{t+3}\). A painted interval starting at \(2^{4k}\) with \(4k\le t+2\) ends at or below the first of these bounds, since \(k\ge3\) gives \(w_k/N_k\le1/64\). All other painted intervals start at or above the second bound. Thus the entire interval in \(m\) is retained.

Take the multiples of 3 and of 5 in \([L,L+w]\) as the reference progressions, and use the band
\[
K_t=[P_t,R_t]=[L+3w/8,L+5w/8].
\]
For \(b\in[L+7w/16,L+9w/16]\) and \(x\in K_t\), we have \(3b-2x\in[L+w/16,L+15w/16]\). The bridge range has length \(w/8\ge128\), so it contains at least six successive multiples of 15, including the four needed for the bridge condition. The margins \(w/16\ge64\) exceed the rounding of the reference endpoints to multiples of 3 or 5. Thus this band meets the comparison hypotheses.

The anchors \(f_0=1\) and \(f_1=6\) in \(m\) coordinates are retained, since their original values are below the first painted interval. The anchors have opposite parity and both are 1 modulo 5. The bands satisfy \(K_{t+1}=2K_t\). The interval \([P_t+3,R_t]\) has length \(w/4-3\ge253\), so take four successive values of residue \(3\pmod{15}\) there. Each is in the first reference residue, and both reflections \(2y-1,2y-6\) are in \([2P_t,2R_t]\) in residue \(0\pmod 5\). The four witnesses have step \(15=\operatorname{lcm}(3,5)\), and the bands escape to infinity. The descent of `descent-with-two-progressions.md` now applies in both slices. \(\square\)
