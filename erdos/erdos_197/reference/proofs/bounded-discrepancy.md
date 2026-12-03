# Unbounded discrepancy in each affine slice

**PROVED**

Let $S\subseteq\mathbb N$ admit an AP-free enumeration. Its discrepancy from density one half,
\[
D(t)=2|S\cap[1,t]|-t\qquad(t\ge0),
\]
cannot be bounded in absolute value. In a two-set solution this must hold in every affine slice, counting consecutive points of the slice.

## Proof

Suppose $D$ is bounded, and let $m,M$ be the minimum and maximum values occurring infinitely often. The values of $D$ eventually lie in $[m,M]$. Fix $s<t$ with $D(s)=m$ and $D(t)=M$, taking $t$ so large that it also exceeds $s$ if $m=M$.

Choose a record $w$ of the enumeration of $S$ whose prefix contains $S\cap[1,t]$. Take $w$ so large that $D(2w-u-1)\in[m,M]$ for all $0\le u\le t$. Write $e(x)=1$ for $x\in S$ and $e(x)=-1$ otherwise, so that $D(x)-D(x-1)=e(x)$. For $1\le u\le t$, the record reflection gives $e(2w-u)=-1$ if $e(u)=1$. Hence $e(2w-u)+e(u)\le0$ for all such $u$.

On $0\le u\le t$ put $G(u)=D(2w-u-1)-D(u)$. Then $G(u)-G(u-1)=-e(2w-u)-e(u)\ge0$ for $1\le u\le t$. Also $D(x)\equiv x\pmod2$ for every $x\ge0$, so every $G(u)$ is odd. At $s$ we have $G(s)\ge0$, hence $G(s)\ge1$. At $t$ we have $G(t)\le0$, hence $G(t)\le-1$. This contradicts monotonicity.

Both colours in a two-set solution must occur infinitely often in every residue class, since otherwise one colour contains an entire infinite arithmetic progression. Restrict the enumeration of either colour to a slice, then rescale it by the increasing affine map from $\mathbb N$ onto that slice. The result is an AP-free enumeration in the rescaled coordinates, where the same proof applies. $\square$
