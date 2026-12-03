# Averaged phase weights control comparisons of real-independent ranks

**PROVED**

Use the recurrent construction of `swapped-reflections-in-recurrent-profiles.md`. One may choose a recurrent profile and measurable functions $m_0,m_1$ on its retained phase group with $m_0+m_1=1$ and $0<m_C<1$ almost everywhere. They have the following comparison properties for either colour $C$.

- If a reference comparison at two phases $v,w$ with real-independent ranks in colour $C$ prohibits a positive-measure part of the colour-$C$ support at the reflected first phase, then $m_C(v)+m_C(w)<1$.
- If $m_C(v)+m_C(w)>1$, the two reference weights in $C$ at $y$ and $2y$ sum to more than one on a positive-measure set of $y$. In particular, when they have real-independent ranks, their strict comparisons can be used in the moving-anchor tests at real coordinate zero.

These assertions hold almost everywhere on the independent phase parameter spaces and the same-kernel angular parameter spaces of `swapped-reflections-in-recurrent-profiles.md`. The second assertion also holds for a fixed affine pairing of phases with absolutely continuous marginals. For example, if both reference phases have $m_C\ge1/2$ and carry a tied real-independent rank, the adjacent-tie test forces the entire reflected support in $C$ to have that rank, wherever the tie test applies.

## The invariant average

Take a minimal closed invariant subset $X$ for $D_2$ in the accumulation set of the old normalized law toward real zero. Choose a point $P\in X$ recurrent toward infinity along powers of four. To see existence, take a minimal closed $D_4$-invariant subset of $X$. Each of its points is recurrent in both directions for $D_4$, by the compact minimality argument of `recurrent-profiles-with-pure-sites.md`. For each $Q\in X$ its colour marginal is that of a rank model obtained by diagonal rescaling retaining the old phases. Thus each colour in every such marginal has positive real weight in every wide band at almost every projected phase, using `no-pure-origin-windows.md` and disintegration.

There is a $D_2$-invariant probability $\mu$ on $X$. Take a weak accumulation point of the averages of finitely many consecutive orbit point masses. Invariance follows by continuity of $D_2$ and cancellation of all but the initial and final terms of these averages. Its support is the whole $X$ by minimality. Let $\bar p_C(y,\xi)$ be the barycentre of the colour-$C$ weights, defined as the bounded density of the barycentre of their real and phase measures on compact positive real bands. It obeys $\bar p_C(2y,\xi)=\bar p_C(y,\xi)$ almost everywhere by invariance, since the action on the colour marginal is real dilation. Define
\[
 m_C(\xi)=\int_1^2\bar p_C(y,\xi)\,dy.
\]
It lies strictly between zero and one almost everywhere. Indeed the barycentre has positive colour mass on a wide band, such as $(1,4)$, over every positive-measure phase set, since each law in $X$ has positive mass there in both colours. The dyadic invariance makes the mass over $(1,4)$ equal to three times the integral over $(1,2)$, so neither $m_C$ vanishes on a positive-measure set. The sum identity follows from the base marginal.

## Transportation of a reference inequality

If for almost every reference pair in a measurable test set the weights in colour $C$ sum to at most one at the two layers $y,2y$, then the average weights $m_C$ sum to at most one on that set. Indeed the two-layer inequality holds for every dyadic dilation of $P$ and passes weakly to every $Q\in X$ by minimality. To check this passage, integrate its left side against a nonnegative bounded test in a compact positive real band and the phase-pair parameter space. Both phase marginals of that test are absolutely continuous with respect to Haar. The resulting integrals are continuous in the law, by approximating integrable tests by continuous tests and using the common base marginal and the bound one for the weights. Integrate the limiting inequalities over $\mu$ and then over $y\in(1,2)$. The integral of the barycentre weight at $2y$ equals its integral at $y$ by invariance. This proves the assertion and the second comparison property of the statement.

Suppose additionally that $m_C(v)+m_C(w)=1$ on a measurable subset of the reference test set. The inequality at the two layers is then an equality in the law $P$ on this subset. In fact the nonnegative deficiency, integrated on this subset and $(1,2)$, is a nonnegative continuous function of the law on $X$, and its average is zero. It vanishes everywhere because $\mu$ has full support. Apply the same argument on every dyadic dilate of $(1,2)$ using dyadic invariance of the barycentre. This covers the positive real axis up to endpoints. Bounds and tests can be exhausted over the finite angular bands and other bounded real parameters when necessary.

## Strictness for a prohibited rank

If the two real-independent references in colour $C$ prohibit positive first-site support, their marginal weight inequality at positive real anchors is the one in `swapped-reflections-in-recurrent-profiles.md`. The argument moving the shift to zero by recurrence supplies the hypothesis for the transportation just proved, hence $m_C(v)+m_C(w)\le1$. If equality held on a positive-measure set of those pairs, the layer weights in $P$ would sum to one. A single positive prohibited anchor now supplies the translated inequality in the same-orientation argument of that note. Iterating and passing to recurrence forces the target profile to be nondecreasing and then constant in the real variable. The source is its complementary constant. The zero-product test on the connected hidden fibres then forces the target constant to be zero or one, by the saturation argument there. Wide-band positivity excludes this, so $m_C(v)+m_C(w)<1$ almost everywhere on the prohibited reference pairs. $\square$
