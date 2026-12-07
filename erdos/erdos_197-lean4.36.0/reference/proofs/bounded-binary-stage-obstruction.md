# No two-colour solution with bounded binary stages

**PROVED**

Fix a nonnegative integer $d$. For each $n\ge1$ choose a colour and an integer stage in $[\lfloor\log_2 n\rfloor,\lfloor\log_2 n\rfloor+d]$. Order each colour by stage and use the least-significant-digit-first binary order within a stage, with zero before one at the first difference. The two resulting orders cannot both avoid monotone three-term APs. The conclusion also holds if the preferences at finitely many low digit depths can vary with colour, stage, and common lower digits, with zero preferred everywhere deeper.

## Proof

For the version with variable preferences through a fixed depth $D$, restrict to the multiples of $2^D$, where $D$ is chosen so that the first differing bit of any two such points has the zero-first rule. Divide by $2^D$ and subtract $D$ from all stage indices. This gives the zero-first case with the same $d$.

Suppose both orders in the zero-first case avoid monotone APs. Use $N_j=2^j$ and label each value by its colour and by its stage minus $j$. The label $(C,t)$ has support in $[2^{t-d},2^{t+1}]$ in the real scale. Apply `three-term-progression-scaling-limit.md` to the indicator functions of the labels. Write $F_{C,t}(x,\xi)$ for the limits on the product of the real line and the phase group. They sum to 1 almost everywhere.

Fix two distinct stages $t,t'$ of the same colour $C$. For positive real $x,y,z=2y-x$, consider the set
\[
S=\{\xi:F_{C,t}(x,\xi)>0,\ F_{C,t}(y,\xi)>0,\ F_{C,t'}(z,\xi)>0\}.
\]
We show that for almost every such $(x,y)$ the set $S$ has Haar measure zero.

Specify residues of the first and second terms modulo $2^{k+1}$ that agree on their first $k$ bits and differ at bit $k$. If $t'>t$, choose the first term to have bit 0 and the second bit 1. If $t'<t$, choose the first term to have bit 1 and the second bit 0. In either case a triple with the indicated stage labels and residues would have its midpoint strictly between its endpoints in the enumeration. Its count is zero at every $j$. The scaling formula for these residue tests gives an integral of a nonnegative function of $(x,y,\xi_1,\xi_2)$ equal to zero. Thus for almost every $(x,y)$ each of the indicated phase integrals vanishes. We work outside the union of these null exceptional sets over all $k$ and residues.

If $S$ has positive measure, there is a positive-measure set of pairs $\xi_1,\xi_2$ with
\[
\xi_1,\ \xi_2,\ 2\xi_2-\xi_1,\ 2\xi_1-\xi_2\in S,\qquad \pi(\xi_1)\ne\pi(\xi_2).
\]
To see this, let $u=\xi_2-\xi_1$. Translation continuity of the indicator of $S$ in $L^1$ makes the four translates needed for these inclusions have positive-measure intersection whenever $u$ is in a sufficiently small neighbourhood of zero. Such a neighbourhood has positive Haar measure, and the kernel of $\pi$ has measure zero. Indeed its finite congruence neighbourhoods have measures $2^{-k}$ by surjectivity. Fubini gives the claim about pairs. Swapping the two phase coordinates preserves these conditions and exchanges the two first-difference orientations. The required orientation therefore occurs on a set of positive measure. A positive-measure subset has fixed least differing bit and fixed residues up to that bit, since there are only countably many possibilities. The relevant product of the three limit functions is positive on that subset, contradicting the vanishing phase integral. This proves the assertion about $S$.

By Fubini, we can fix one phase $\xi$ for which the label limits sum to 1 almost everywhere on the positive real axis, and for which all the preceding assertions hold for almost every $(x,y)$. Choose at each such real number the first label of positive weight in a fixed enumeration of the labels. This is a measurable two-colouring with measurable stages. The null set of unlabelled values can be assigned arbitrary labels because its affine preimages in the space of pairs have measure zero. If the first two terms of a progression lie in one stage of a colour and its reflection lies in a different stage of that colour, all three indicated weights are positive. The assertion about $S$ excludes this for almost every pair. The stages have multiplicative extent at most $2^{d+1}$. The contradiction now follows from `reflection-closed-measurable-stages.md`. $\square$
