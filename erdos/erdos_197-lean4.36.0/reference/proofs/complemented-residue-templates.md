# Obstruction to complementing the old anchor residues

**PROVED**

Suppose a two-colouring $c$ of the positive integers admits the following data for arbitrarily large $H$.

- There is an even modulus $M>H$ and a colouring $d$ of its residues with $d(f\bmod M)=1-c(f)$ for $1\le f\le H$.
- Each colour $C$ has a preferred parity $e_C$. For every $1\le f\le H$ of colour $C$, if $y>H$ and $z=2y-f$ have residue colour $C$ and opposite parities, then $z$ has parity $e_C$.

Then at least one colour of $c$ contains an infinite arithmetic progression. The second condition is necessary for the proposed extension based on these residue colours and a binary order of the residues. The old anchor $f$ precedes the new midpoint $y$, so $z$ must precede $y$.

## Proof

For an unbounded sequence of $H$ we can take the same pair of preferred parities. Fix a positive integer $v$ with $c(v)=1-C$ and parity $e_C$. Take positive integers $u,w$ of the opposite parity with $u+w=2v$. We claim $c(u)=c(w)$. Otherwise exchange $u$ and $w$ if necessary so that $c(u)=C$ and $c(w)=1-C$. Take $H$ from the sequence above all three integers. The colour assignments at residues $v,w$ are both $C$. With anchor $f=u$ and midpoint $y=tM+v$ for large $t$, the reflection is $z=2tM+w$. They have the preferred and nonpreferred parities of $C$, respectively. This violates the second condition.

If the two preferred parities agree, reflection about every positive $v$ of that parity preserves the colours of opposite-parity pairs of positive endpoints. For any positive $u$ of the other parity, choose $v$ of the preferred parity greater than $u$. Apply reflection about $v$ and then about $v+2$. The intermediate point $2v-u$ is positive and the final point is $u+4$. It follows that $c(u)=c(u+4)$ for every such $u$, giving an infinite monochromatic progression.

Now suppose the preferred parities differ. Put $X=\{x:x\bmod 2=e_0,\ c(x)=1\}$ and $Y=\{y:y\bmod 2=e_1,\ c(y)=0\}$. If either set is finite, its whole parity class is eventually monochromatic. If both are infinite, choose $x\in X$ and $y\in Y$ with $x<y$. The reflection symmetry at $y$ puts $2y-x$ in $X$. The symmetry at $2y-x$ then puts $2(2y-x)-y$ in $Y$. Iterating, the progression with first term $x$ and difference $y-x$ alternates between $X$ and $Y$. Each of the two subsequences consists of an infinite monochromatic arithmetic progression.

An infinite arithmetic progression cannot have a valid enumeration. In the restriction of an enumeration to the progression, take its first value $a$ and first later value $b>a$. The reflected value $2b-a$ belongs to that progression and exceeds $b$. It therefore occurs after $b$, giving a monotone progression. Any enumeration of a superset restricts to an enumeration of its infinite subset. $\square$
