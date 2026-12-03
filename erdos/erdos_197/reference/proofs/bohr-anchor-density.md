# Density of both anchor colours in compact phase groups

**PROVED**

Suppose the two classes of a colouring of $\mathbb N$ have AP-free enumerations. Let $H$ be a compact metrizable abelian group generated topologically by $\delta$. For each colour $C$, each nonempty open set $U\subset H$, and each integer $L$, there is an anchor $a>L$ of colour $C$ with $a\delta\in U$.

## Proof

Every positive tail of the orbit $n\delta$ is dense in $H$. In fact, compactness gives arbitrarily large positive indices with phase arbitrarily close to zero. One can take a difference of two indices in the same member of a finite cover by sets of small diameter, with the difference arbitrarily large. Adding any fixed signed index gives the claimed density.

Suppose, towards a contradiction, that all sufficiently large integers with phase in $U$ have colour $D=1-C$. Fix $u_0\in U$ and choose an open neighbourhood $V$ of $u_0$ such that $2\overline V-u_0\subset U$. For each $v\in\overline V$, the open set $U\cap(2v-V)$ contains $2v-u_0$. Choose a sufficiently large anchor $a$ with phase in that intersection. The anchor has colour $D$. The condition $2w-a\delta\in V$ holds on an open neighbourhood of $v$ in $\overline V$. A finite subcover gives finitely many anchors that realize the condition for every $w\in\overline V$.

Take an integer $y$ with $y\delta\in V$ above the maximum of the prefix through all the selected anchors in the enumeration of $D$. Choose an anchor $a$ from the finite subcover for $w=y\delta$. The reflection $2y-a$ is larger than $y$ and also has phase in $V\subset U$, so it has colour $D$. Since $a$ precedes $y$, AP avoidance forces $2y-a$ to precede $y$. The reflected value still exceeds the prefix bound. Repeating gives an infinite strictly decreasing sequence of positions in the enumeration of $D$, a contradiction. $\square$
