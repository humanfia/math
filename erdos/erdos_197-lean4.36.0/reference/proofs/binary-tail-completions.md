# Binary-digit orders cannot complete both prefixes

**PROVED**

Suppose each colour of a two-colouring $c$ of $\mathbb N$ occurs infinitely often in each residue class. There is a finite set $F$ of anchors with the following property. For $H\ge\max F$, no colouring $d$ above $H$ and no pair of binary-digit orders on its two classes satisfy every comparison $2y-f\prec y$ when $y>H$ and $f,y,2y-f$ have the same colour. Here $f\in F$ uses its colour under $c$. A binary-digit order compares digits starting with the least significant. Its preferred bit at the first difference can depend on the colour and on the common lower digits.

## Equal preferences at a node

Work in the normalized coordinates of one fixed residue class modulo $2^j$. The preference at this node is the preferred parity in those coordinates. Suppose both colours have the same preference $e$. For each of the two colours of $f$, include actual anchors with consecutive normalized entries of step four, $f,f+4$, of parity $1-e$ and of opposite colours. Along any given progression of step four in the normalized coordinates both colours occur infinitely often. This ensures both directions of transition and hence all the required pairs.

For a normalized midpoint $y$ of parity $e$ in colour $C$, an anchor $f$ of opposite parity in colour $C$ forces $2y-f$ to have colour $1-C$. Otherwise $y$ would precede $2y-f$ by parity. The reflections from $y$ through the anchor $f$ and from $y+2$ through $f+4$ coincide. If $y,y+2$ have the colours of $f,f+4$ respectively, the common reflection is forced into both colours. Both directions of transition are excluded, so all sufficiently large entries of the preferred parity in these coordinates have one colour. In particular there is a monochromatic tail in one of the two child residues modulo $2^{j+1}$.

Include the anchor pairs for both choices of $e$ at the root and at its two children. This needs only finitely many anchors. The remaining case is that the two colours have opposite preferences at all three nodes.

## Opposite preferences through the first two digits

The two orders on the four residues modulo 4 are reverses of each other. Let $v,r,w$ be residues with $v$ before $r$ before $w$ in the order of colour 0. As integers take them in $[0,3]$. Any sufficiently large point of residue $r$ and colour 0 reflects from an anchor $a$ of colour 0 and residue $2r-w$ to a point of residue $w$ and colour 1. The residue comparison forces the colour change because the reflection would follow its midpoint in the colour-0 order. Reflect the resulting point from an anchor $b$ of colour 1 and residue $2w-r$ to a point of residue $r$ and colour 0. In the same way, a point of residue $r$ and colour 1 reflects through colour 0 and residue $v$ back to colour 1 and residue $r$. The anchors for the latter two reflections are $b'$ of colour 1 and residue $2r-v$, and $a'$ of colour 0 and residue $2v-r$.

Write the starting point as $r+4t$. The resulting points are $r+4(4t-g_0)$ for a colour-0 start and $r+4(4t-g_1)$ for a colour-1 start, where
\[
g_0=(2a+b-3r)/4,\qquad g_1=(2b'+a'-3r)/4.
\]
Choose $a,b,b'$ first. Then choose $a'$ of its specified colour so that $g_1\equiv g_0\pmod 4$ and $g_1>g_0$. This prescribes a residue of $a'$ modulo 16 consistent with its specified residue modulo 4. Let $h=(g_1-g_0)/4>0$. If $r+4t$ has colour 0 and $r+4(t+h)$ has colour 1, their two-step reflections coincide and give opposite requirements. Thus on each residue of $t$ modulo $h$, colour 0 cannot be followed by colour 1 at sufficiently large $t$. The colours eventually stabilize on each such residue. Consequently there is a monochromatic tail in a residue modulo $4h$.

There are finitely many choices of the order on four residues. For each one, choose the three residues and four anchors, and include them in $F$.

## Contradiction in a monochromatic residue

For each modulus $D$ that can arise above, include two distinct anchors of each colour in each residue modulo $D$. This is possible by the hypothesis on $c$. Suppose one such residue has an eventually monochromatic tail of colour $C$. Take the two anchors of colour $C$ in this residue and let $k$ be their first differing digit. One anchor $f$ has the nonpreferred digit at their common node. Since the anchors agree modulo $D$, one has $\nu_2(D)\le k$. Choose a sufficiently large $y$ in the residue with $y-f\equiv 2^k\pmod{2^{k+1}}$. The congruences are compatible because $\nu_2(D)\le k$. Both $y$ and $z=2y-f$ are in the monochromatic tail. Their first differing digit is $k$, where $y$ is preferred and $z$ has the digit of $f$. This gives $y\prec z$, contrary to $z\prec y$. $\square$

In a two-set solution the hypothesis on $c$ is necessary. If one colour occurs only finitely often in a residue class, the other contains an entire infinite arithmetic progression. Restrict an enumeration to that progression. If its first element is $a$ and its first subsequent element larger than $a$ is $b$, then $2b-a$ belongs to the progression and follows $b$. This gives a forbidden monotone triple.
