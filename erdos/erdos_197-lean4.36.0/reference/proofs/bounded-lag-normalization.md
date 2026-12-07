# Normalization and compactness for bounded lag

**PROVED**

Fix a real number $\lambda\ge1$. A two-set solution with eventual lag at most $\lambda$ exists if and only if for each $N\ge2$ there is a partition of $[1,N]$ into two AP-free orders with the following properties. The first order starts at 1 and the second at 2. If $y$ precedes $x$ in its order, then $y\le\lambda x$.

## Proof

Given a solution, let $a$ be the first entry of the first list. Choose a numerical record $w$ of the second list so large that $d=w-a\ge a$ and $w$ exceeds the thresholds for the eventual lag bounds in both lists. Restrict each list to the range of $\phi(i)=a+(i-1)d$ for $i\ge1$. On this progression the first entry of the first list is $a$. Every earlier entry of the second list is less than $w$ and differs from $a$, hence lies outside the progression. The first entry of the restricted second list is therefore $w=\phi(2)$.

Transfer the orders back through $\phi$. An earlier entry $j$ and a later entry $i$ in either order satisfy $i>1$ because 1 begins its order. Thus $\phi(i)\ge w$ and the eventual lag bound applies. It yields
\[
dj\le \lambda di+(\lambda-1)(a-d)\le \lambda di,
\]
so $j\le\lambda i$. The affine map preserves arithmetic progressions. Restriction to $[1,N]$ proves the finite assertion.

For the converse, take the tree of finite pairs of orders satisfying the assertion, with restriction to the preceding interval as the parent and the unique orders on $[1,2]$ as the root. Each level is nonempty and finite. At each level choose a child with descendants in arbitrarily high levels, which exists because each node has finitely many children. The resulting branch defines a partition and two compatible infinite orders. Each order is AP-free since any three values occur together in some finite truncation. A value $x$ has only finitely many predecessors, all drawn from $[1,\lfloor\lambda x\rfloor]$. Both classes must be infinite. Otherwise the other class contains a whole tail of $\mathbb N$ and its order restricts to an enumeration of that tail. In such an enumeration the first entry $u$, the first later entry $v>u$, and the still later value $2v-u$ form an increasing progression. Finally, an infinite order with finite predecessor sets has type $\omega$, since the number of predecessors gives the order-preserving bijection to the nonnegative integers. $\square$
