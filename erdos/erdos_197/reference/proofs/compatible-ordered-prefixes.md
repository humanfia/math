# Compatible finite ordered prefixes

**PROVED**

For a finite AP-free list $P$, let $K(P)$ be the set of positive integers outside $P$ of the form $2y-x$ with $x$ before $y$ in $P$. Let $P_0,P_1$ be disjoint finite AP-free lists. A colouring of the remaining integers satisfies every constraint from progressions with at least two listed terms exactly when each member of $K(P_C)$ has colour $1-C$. Thus such a colouring exists exactly when $K(P_0)$ and $K(P_1)$ are disjoint.

Given compatible prefixes and an unlisted integer $n$, there is a compatible finite extension that lists $n$ in colour $C$ if and only if there is one extending only $P_C$ and using new entries only from $K(P_{1-C})\cup\{n\}$. This gives a finite test for reachability of one prescribed integer from the current prefixes.

## Proof

A progression with at least two listed terms in its colour can violate the order with an unlisted term only when the listed terms include its midpoint $y$ and one endpoint $x$ before $y$. The other endpoint is $2y-x$. If this endpoint is positive and unlisted, it must have the other colour, since an unlisted point of the same colour would be after $y$. If the two listed terms are endpoints and the midpoint is unlisted, the midpoint follows both endpoints. If the midpoint is listed before the one listed endpoint, it is before both endpoints. Progressions with all terms listed are checked by the AP-free hypothesis. Each set $K(P_C)$ misses $P_C$ by definition. Its intersection with $P_{1-C}$ already has the required colour. Therefore the two sets of requirements are consistent exactly when they are disjoint.

For the forward implication about reaching $n$, take a compatible extension listing $n$ in colour $C$. From its colour-$C$ list retain $P_C$, the entry $n$, and all its entries in $K(P_{1-C})$. This restriction is AP-free, and $P_C$ is still a prefix. Keep the other list at its original prefix. If the restricted list has a positive reflection $z$ outside itself from an earlier endpoint and a later midpoint, and $z\in K(P_{1-C})$, then $z$ was not deleted, so $z$ was outside the original extended colour-$C$ list too. The opposite prefix's requirements are preserved under extending that prefix, because a required integer must have the other colour and can never be appended in the colour that requires it. The two requirements at $z$ would have conflicted in the given extension. Hence the restricted lists are compatible. The reverse implication follows since the restricted type of extension is one of the allowed finite extensions. $\square$
