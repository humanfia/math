# Compatible prefixes with prescribed initial colours

**PROVED**

For any positive integer $N$, every assignment of colours to $[1,N]$ agrees with some pair of compatible finite ordered prefixes that cover $[1,N]$. Compatible means that every unlisted value can receive a colour satisfying the two prefixes' requirements in `compatible-ordered-prefixes.md`.

## Proof

Choose a power of two $M>N$. Assign the residues modulo $M$ the prescribed colours on the residues of $1,\ldots,N$, and choose the other residue colours arbitrarily. Order the residues by reading the binary digits from least significant to most significant, with digit 0 first at the first difference. Let $\rho(r)$ be the rank of residue $r$ in this order, with ranks from 0 to $M-1$.

For each residue $r$, list all its positive integers at most $U_r=N2^{M-\rho(r)}$ in the assigned colour. Each colour's prefix is the binary order on all its listed integers, again comparing digits from least significant to most significant. In any arithmetic progression, at the first bit where its terms differ the endpoints share one bit and the midpoint has the other. Thus these lists are AP-free. The prescribed initial values are all listed since every cutoff is at least $N$.

Consider $x$ before $y$ from a single prefix and $z=2y-x>0$. If the residues of $x,y$ differ modulo $M$, then the binary digit at their first difference is shared by $x,z$, so $\rho(z\bmod M)<\rho(y\bmod M)$. Consequently $z<2y\le 2U_{y\bmod M}\le U_{z\bmod M}$ and $z$ is listed in its assigned colour. If the residues of $x,y$ agree, then $z$ is in their residue, which was assigned to their own prefix colour. Hence every unlisted integer forced by this prefix is in one of its assigned residues. The corresponding residue sets of the two prefixes are disjoint. Listed integers in the opposite prefix already have the required opposite colour, so the requirements of the two prefixes are consistent. $\square$
