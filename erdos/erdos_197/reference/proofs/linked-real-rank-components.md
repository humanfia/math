# Linked real fibres force a second stable rank

**PROVED**

Use two projected phases where the real component comparisons of `stable-ranks-near-real-zero.md` and the wide-band positivity of `no-wide-window-at-almost-every-angle.md` hold. Allow a fixed positive dilation of the real coordinate in either fibre. Write $f(x),g(x)$ for the projected weights of a colour $D$ on these coordinates. Suppose $f(x)+g(x)\ge1$ almost everywhere on the positive axis. If either section has a nonempty pure real interval in either colour, then $D$ has a stable rank near zero in at least one of the two sections.

In particular, use a generic pair of projected phases sampled independently in the fixed factors over moving phases $q,2q$. Suppose colour $C$ has real-independent ranks in both and its rank strictly increases from the first to the second. Then if either phase has a pure real interval, the rank of $1-C$ stabilizes near zero at one of the phases. The independent anchor comparison of `anchored-comparisons-on-phase-cosets.md` gives the weight sum at most one in $C$ after doubling the real coordinate in the second phase. Averaging over the two hidden fibres is valid because the known ranks agree throughout the respective connected supports. When a reference weight is zero its sum with the other weight is already at most one. Thus $D=1-C$ meets the displayed hypothesis.

## Components and near-maximal intervals

Suppose $D$ has no stable rank near zero in either section. For each pure $D$ interval $I=(a,b)$ write $(u,v)$ for its common-rank component, which consists of the open interval about $I$ containing no essential support of a different rank of $D$. Its left endpoint satisfies $u>0$, since $u=0$ would supply stability near zero. The real component test gives $u\le 2a-b$ and $v\ge2b-a$. At either finite boundary $c>0$, the positive part of $(2I-c)\cap(u,v)$ is pure in $1-D$. For a positive-measure set of disagreeing anchors $c$ arbitrarily close to $u$, the section's weight $p$ in $D$ satisfies
\[
p(y)+p(2y-c)\le1
\]
for almost every $y$ with $y,2y-c\in(u,v)$. Use the real fixed-phase version of the component and anchor tests. These properties are invariant under a fixed positive real dilation. Also, purity in $1-D$ at one section gives purity in $D$ at the same normalized interval in the other by $f+g\ge1$.

Let $P>1$ be the supremum of pure interval ratios in both sections and colours. We have $P\le2$. The transfer of pure $1-D$ intervals across the two sections supplies a sequence of pure $D$ intervals with ratios tending to $P$, in one section after a subsequence. In any such sequence extract a limit $\tau=\lim u/a$ in $[0,2-P]$. If $\tau>0$, then $2a<u+v<2b$ eventually. Indeed, when $u+v\ge2b$ the full reflected interval $2I-u$ lies in the component, with improvement in ratio $(b/a-1)u/(2a-u)$ bounded away from zero. When $u+v\le2a$ the full reflection $2I-v$ lies in the component, with improvement $(b/a-1)v/(2a-v)$ also bounded away from zero. Both cases contradict the supremum. Therefore the opposite-colour strips $(u,2b-v)$ and $(2a-u,v)$ have ratios at most $P$. Their bounds give $2b-Pu\le v\le P(2a-u)$ and hence $v/a\to P(2-\tau)$. The strips have ratios tending to $P$ and starts tending to $\tau$ and $2-\tau$ in units of $a$. If $\tau=0$, the same exclusion of $u+v\le 2a$ and the lower bound from the left strip, when nonempty, give $\liminf v/a\ge 2P$. The lower bound also holds if $u+v\ge2b$ or $v$ is infinite.

Two families of pure $D$ intervals of ratios tending to $P$ in the same component must have asymptotically equal starts if their starts have a finite positive limiting ratio and $u/a\to\tau>0$ for the first family. Indeed $u,v$ are the same for both. The estimate $v=2b-Pu+o(a)$ then applies to both families and equates their normalized right endpoints.

## A component approaching zero on its scale

For a near-maximal family with $\tau>0$, take the left strip in $1-D$ and transfer it to a pure $D$ family in the other section. Its relative start is $\tau$, and let $\tau^+$ be its own limiting left-boundary fraction after extraction. If $\tau^+=0$ we have a family with normalized left boundary zero. If $\tau^+>0$, transfer its right opposite-colour strip back to the original section. The resulting near-maximal $D$ family has limiting start $\lambda=\tau(2-\tau^+)$ in units of the original start.

Fix $0<\varepsilon<\min(P-1,(P-1)^2)/4$. If $\tau^+\ge\tau-\varepsilon$, then $\tau<\lambda<2-\tau$. For the second inequality use $(1-\tau)(2-\tau)>\tau\varepsilon$, which follows from $\tau\le2-P$. The returned interval is strictly inside the original component in normalized coordinates. The shared-component estimate gives $\lambda=1$, which implies $\tau-\tau^+=(1-\tau)^2/\tau\ge(P-1)^2$. Hence the asserted bound on $\tau^+$ is impossible. Continuing at each transferred left strip drops the boundary fraction by more than $\varepsilon$ at every step where the new fraction is positive. Within finitely many steps there is a family with fraction zero. If $P=2$, the bound $\tau\le2-P$ gives fraction zero at the start. In all reflections and transfers one can use interior rational approximations with normalized errors tending to zero.

## A second component on a comparable scale

Call the section just obtained $f$, with pure $D$ intervals $I_j=(a_j,b_j)$, and call the other section $g$. The names may be exchanged since the weight inequality is symmetric. In the first component choose a disagreeing anchor $c_j>0$ with $c_j/a_j\to0$. Its inequality makes the shifted half $(I_j+c_j)/2$ pure in $1-D$ in $f$, and hence pure in $D$ in $g$. Its limiting start in units of $a_j$ is $1/2$.

Consider any near-maximal pure $D$ family in $g$ with starts $d_j$ and $d_j/a_j\to\rho\in(0,1/2]$. If its left-boundary fraction is positive $\tau$, take its opposite strips $L_j,J_j$ of relative starts $\tau$ and $2-\tau$ in units of $d_j$. They are pure $D$ in $f$ by the weight inequality. Both strips, their shifted halves, and the shifted double of $L_j$ lie inside the first component for large $j$. In units of $a_j$ their left endpoints have positive limits and their right endpoints have limits at most $P$, while the component boundaries satisfy $u_j/a_j\to0$ and $\liminf v_j/a_j\ge2P$. Apply the same anchor $c_j$ in $f$. This makes $(L_j+c_j)/2$, $(J_j+c_j)/2$, and $2L_j-c_j$ pure in $1-D$ in $f$, so they are pure $D$ in $g$.

The first new family is a downward step of relative start $\tau/2$ and the third is an upward step of relative start $2\tau$. Start from the transferred half of $I_j$. Take $M+1$ downward steps, with $M>1/\varepsilon$ an integer, unless a fraction zero occurs earlier. These steps leave the limiting start in units of $a_j$ positive and at most $2^{-M-2}$. During the next $M$ upward steps that start stays at most $1/2$. If the upward family has positive fraction $\tau^+$, take the shifted half of its right strip by the same procedure. Its limiting start in units of the pre-step interval is $\tau(2-\tau^+)$, so the previous shared-component argument drops the boundary fraction by more than $\varepsilon$. These finitely many steps must reach fraction zero in $g$. We now have two families with normalized fraction zero and ratio of starts tending to a fixed number in $(0,1/2]$.

## Translation of a pure interval

In the two components write $c_j$ for the anchor in $f$ and $c'_j$ for a disagreeing anchor in $g$ with $c'_j/d_j\to0$. The choices for the second anchor come from a positive-measure set so take $c'_j\ne c_j$. For $y,2y-c_j$ in the first component and $y,2y-c'_j$ in the second, the two anchor inequalities and $f+g\ge1$ give
\[
 f(2y-c_j)\le 1-f(y)\le g(y),\qquad
 g(2y-c'_j)\le 1-g(y)\le 1-f(2y-c_j)\le g(2y-c_j).
\]
Put $h_j=c'_j-c_j$ and $z=2y-c'_j$. Take a lower band endpoint $l_j=o(d_j)$ larger than four times the sum of both left boundaries and both anchors, and upper endpoint $3Pd_j/2$. The required component containments hold for all large $j$ whenever $z,z+h_j$ belong to that band. Hence $g(z)\le g(z+h_j)$ there almost everywhere.

The second pure $D$ interval and its shifted half in $1-D$ lie strictly inside this band. Each has length bounded below by a positive multiple of $d_j$, whereas $|h_j|=o(d_j)$. If $h_j>0$, propagate the pure $1-D$ interval to the left by $g(z)\le g(z+h_j)$. If $h_j<0$, propagate the pure $D$ interval to the left by the same inequality. The translated intervals overlap at each step. Finitely many steps for each $j$ reach arbitrarily close to the lower band endpoint. The resulting pure interval has ratio greater than two for large $j$, a contradiction. Thus $D$ must have a stable rank near zero in at least one section. $\square$
