# Sparse fixed-step colour transitions under common binary ranks

**PROVED**

Suppose the rank limit of `anchored-rank-limits.md` has a single binary phase rank function for each colour wherever that colour has positive weight. The colour weights can depend arbitrarily on real and phase coordinates. Along the defining subsequence $N_j$ there are a power of two $M$, a residue $r$ modulo $M$, and a fixed positive multiple $h$ of $M$ such that, on every compact positive real band, at most $o(N_j)$ integers $n$ in residue $r$ satisfy $c(n+h)\ne c(n)$. In some fixed affine slice, both colours then have arbitrarily long runs.

## Comparing residue classes

Write $p=p_0$. The independent comparison in `anchored-comparisons-on-phase-cosets.md` gives $p(x,\xi)+p(2x,\eta)\le1$ whenever the residue of $\xi$ precedes the residue of $\eta$ in colour 0. The weights may be zero. If either is zero the inequality follows directly from the weight bound. The corresponding inequality in colour 1 uses the weights $1-p$. For almost every $(x,q)$, we can choose the phases independently in any specified residue of their respective cosets over $q$ and $2q$. Each such residue has positive conditional Haar measure because the unit shift generates all residues.

If the two binary preferences agree at the root or either child of the root, choose residues $r,w$ modulo $M\in\{2,4\}$ with $r$ before $w$ in both colours. For almost every $(x,q)$ the two inequalities then give
\[
p(x,\xi)+p(2x,\eta)=1
\]
for almost all pairs of phases in residues $r,w$ in the relevant cosets. Independence makes each weight essentially constant on its restricted coset. In particular the equality holds along $\eta=2\xi-a\delta$ at every fixed anchor $a$ in residue $2r-w$, almost everywhere in the source residue. The marginal maps preserve null sets, so the exceptional sets for the constant weights can be removed before evaluation along this affine map.

The joint event of colour agreement along this map in the colour of $a$ has probability zero. Its two marginal probabilities sum to one by the equality. Thus the two colours are opposite almost surely. On every compact positive real band this gives only $o(N_j)$ exceptions to the actual flip $c(2n-a)=1-c(n)$ when $n\equiv r\pmod M$. Choose any two positive anchors $a,b$ in residue $2r-w$ with $b-a=2h>0$ and $h$ a multiple of $M$. They can have either colour. The reflections from $n$ and $n+h$ coincide, so the flips force equal colours at those two sources except on $o(N_j)$ entries on the band.

## Reverse preferences

Otherwise the orders on the four residues modulo four are reverses. Choose residues $v,r,w$ in order in colour 0 and put $M=4$. For almost every $(x,q)$, take independent phases in residue $r$ at $(x,q)$ and $(4x,4q)$, with weight values $p_s,p_t$. At $(2x,2q)$ one can use an independent phase in residue $w$, of weight $p_w$. The comparison in colour 0 from $r$ to $w$ and in colour 1 from $w$ to $r$ give
\[
p_s+p_w\le1,\qquad p_w+p_t\ge1,
\]
so $p_s\le p_t$. Using residue $v$ in the intermediate coset instead, the colour-1 comparison followed by the colour-0 comparison gives $p_s\ge p_t$. Both inequalities hold almost everywhere in the independent source and final phases by Fubini. Thus the source and final weights agree and are constant on their restricted cosets. The intermediate weights in each path are the complementary constant, since both comparisons there must be equalities.

Choose a colour-0 anchor $a$ in residue $2r-w$, and two colour-1 anchors $b,b'$ in residue $2w-r$ such that $b'-b=4h>0$ for a multiple $h$ of $M$. The two latter anchors can be chosen in the same residue modulo $4M$ by the necessity of both colours in every affine slice. The equalities of marginal weights along the edges hold almost everywhere under their affine phase transports, as in the first case. For each edge the comparison in the anchor's colour and saturation of its marginal weight sum force a flip with only $o(N_j)$ exceptions on every fixed compact positive real band. Both two-step paths through residue $w$ preserve the source colour with $o(N_j)$ exceptions. The exception estimate for the second step pulls back under the injection $n\mapsto 2n-a$ and can be counted on a larger compact band. Since
\[
4n-2a-b=4(n+h)-2a-b',
\]
the colour of $n$ equals that of $n+h$ outside $o(N_j)$ entries of the source residue on each band.

In either case the integers of residue $r$ in a band, divided into the finitely many residues modulo $h$ it contains, have $o(N_j)$ transitions along step $h$. Since the band has a positive multiple of $N_j$ entries, at least one of these affine slices has runs of unbounded length. One colour has such runs along a subsequence. The record reflection argument restricted to that slice transfers each finite run into the opposite colour, in the divided coordinates. Thus both colours have arbitrarily long runs in that slice. $\square$
