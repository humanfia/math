# Angular support density and its equality case at one real layer

**PROVED** conditional on the rank model and the angular strict progression test.

For almost every positive real coordinate and ordinary residue, consider the conditional phase fibre of the rank model. If a colour has no common rank on its positive conditional support in the fibre, the Haar measure of that support is at most one half. If neither colour has a common rank on its support, the weights are deterministic on the fibre and the colours occupy complementary half-arcs of a continuous character of the connected component. An empty support is allowed in the common-rank alternative. The real coordinate is fixed in these conclusions.

## Ties at a single real layer

Use a continuous dense real homomorphism $u$ into the connected component. If this component is trivial, the assertion follows from conditional rank uniqueness at one real and phase point. In the other case choose an angular chart $u(t)+\kappa$ as in `dense-real-supports-and-ordinary-ranks.md`. The strict comparisons hold for almost every angular progression at the same real coordinate and the same kernel phase. Use the strict comparison with independent real and phase parameters, then specialize the kernel phases and the real increments by translation continuity as in that note. Thus at almost every real coordinate $x$ and kernel phase $\kappa$, the supported angular ranks are countably valued up to angular null sets, by `atomic-measurable-ranks.md`.

Select all positive-measure angular levels by rational quantiles on bounded angular intervals. Each selected field $R(x,\kappa)$ has an atomless law on its selection domain for Lebesgue measure in $x$ and Haar measure in $\kappa$. An atom there would give positive integrated rank mass by integrating over the angular level sets and using the positive colour weight there. Bounded exhaustion and the integrated rank bound justify this even when the angular masses have no common positive lower bound.

The adjacent-tie rule now holds for almost every same-layer angular progression, in either orientation. Fix reference angles $t,s$ and the reflected angle $2t-s$. If the two reference ranks tie at a selected value and the reflected rank differs on a positive measure of $(x,\kappa)$, restrict to a bounded positive real band and two separated rank bins. There is a positive-measure test set $E$ of $(x,\kappa)$ where both reference weights and the disagreeing reflected weight are positive in the specified bins. Sample two independent points of $E$ with both reflected points in $E$ as well. Translation continuity of the indicator of $E$ on $\mathbb R\times\ker\gamma$ gives positive measure of such pairs, where $\gamma$ is the angular chart character. Their selected reference ranks differ almost surely by atomlessness. Assign the two points to the midpoint and final reference in either order, keeping the reference angles fixed. In one order the strict comparison continues from the differing rank at the reflected point through the midpoint to the final reference. All real coordinates are positive on the test. Reversing the numerical direction of the progression preserves strict monotonicity. The independent progression rule gives a contradiction. Fubini and the countable choices of rank fields and bins give the same-layer tie rule.

## Disjoint midpoint images

Fix a generic angular line in the layer. For one colour let $S$ be its supported set on this line. For each rank $R$ take the open components of the complement of the essential support of the sites of $S$ with rank different from $R$. Almost every site of rank $R$ belongs to one of these components. Indeed at a density point of its rank level the convolution of two copies of that level at a reflected angle is positive. The adjacent-tie rule excludes every other rank on an open interval about the point. We discard components that have zero measure of rank $R$.

Write $J_i=(u_i,v_i)$ for such a component, $S_i$ for its supported sites and $[a_i,b_i]$ for their essential convex hull. The hull interiors for different components are disjoint. Their union covers $S$ up to null sets. If the colour has no common rank on its support in the fibre, every $J_i$ on a generic line is bounded. In fact for each rational rank bin and the support indicator the positive and negative time averages along the dense flow converge along a common subsequence of lengths almost everywhere to the conditional Haar means. Fourier approximation on the compact group gives $L^2$ convergence and a subsequence works for the countably many tests. An unbounded component would force the whole fibre rank law on the support to concentrate at its one rank. The argument applies when the support has positive measure, as is required for the absence of a common rank.

The two sets
\[
L_i=(u_i+S_i)/2,\qquad R_i=(v_i+S_i)/2
\]
lie in the complement of $S$ up to null sets. For example take disagreeing endpoints tending to $u_i$ from its essential support, eligible for almost every other endpoint by Fubini. A midpoint in $J_i$ can have only the rank of $S_i$ if the colour is present. The adjacent tie of that midpoint and the endpoint in $S_i$ excludes the disagreeing endpoint. Translation continuity passes this exclusion to $u_i$ on compact subintervals of $J_i$. The upper boundary gives the other exclusion.

All these images are disjoint up to endpoints. The two images for one component lie on opposite sides of $(u_i+v_i)/2$. If $i$ precedes $j$ in the order of their hulls, then $b_i\le u_j$ and $v_i\le a_j$. This follows from the presence of the other rank if the ranks differ. If the ranks agree, their distinct open components are separated by the essential support of a different rank. Thus the right image of $i$ ends no later than $(b_i+a_j)/2$, and the left image of $j$ starts no earlier than this point.

Since each of the two images has half the measure of $S_i$, the support occupies at most half the Haar measure of the fibre. For a precise averaging argument, keep only source points for which both image displacements are at most a fixed integer $K$. All their images for source points in $[-H,H]$ are disjoint and lie in the complement of the support in $[-H-K,H+K]$. Along the generic line divide by $2H$ and use the time mean subsequence for the eligible source set and the complementary support. Let $K$ tend to infinity since both boundaries are finite almost everywhere on the support. The image union itself has conditional Haar measure at least that of the support by the same argument with the image indicator in place of the complementary support. The eligibility and image sets are measurable. For example enumerate the selected angular levels on each line and their open components using rational inner intervals, then test membership in each affine image using its inverse affine map. All definitions are equivariant under changes of base point along the line, so they define measurable sets on the phase fibre up to null sets. This also justifies using their indicators in the time mean subsequence.

## When the two images fill every gap

Suppose the support has conditional Haar measure one half and has no common rank. Its image union fills the complementary support up to null sets by the preceding argument. Consequently for every component on a generic line,
\[
\mathbf1_{K_i}=\mathbf1_{S_i}+\mathbf1_{L_i}+\mathbf1_{R_i}\quad\text{almost everywhere},
\qquad K_i=((u_i+a_i)/2,(v_i+b_i)/2).
\]
Indeed no other component or its images meet the interior of $K_i$. All other components lie outside $J_i$ and their images are ordered by the same hull and endpoint inequalities. Inside $K_i$ the only supported sites are in $S_i$ and the complement is covered by their images. The three sets on the right lie in $K_i$.

Normalize $J_i$ to $(0,1)$ and write $f=\mathbf1_{S_i}$ and $k=\mathbf1_{(c,d)}$ for the normalized indicators. Let $Tt=2t\pmod1$. The displayed identity becomes $f+f\circ T=k$, since the two midpoint images are the two inverse branches of $T$. Positive measure of $S_i$ implies $d-c>1/2$. If $d-c=1$, then $f=f\circ T^2$ almost everywhere and ergodicity would imply $f=1/2$, impossible for an indicator.

For $1/2<d-c<1$, the Fourier recursion at an odd frequency $m$ gives
\[
\sum_{j\ge0}(-1/2)^j\big(e^{-2\pi i m2^j c}-e^{-2\pi i m2^j d}\big)=0.
\]
Indeed at frequency $m$ the coefficient of $f$ equals that of $k$, and at $2^j m$ with $j\ge1$ the coefficient of $f$ plus its predecessor equals that of $k$. Iterate and use decay of the Fourier coefficients of $f$. The formula for the coefficients of an interval gives the displayed series. Let $U$ denote translation by one half on the circle and put $\nu=(1-U)(\delta_c-\delta_d)$. Vanishing of the odd coefficients gives
\[
\nu+\sum_{j\ge1}(-1/2)^j(1-U)(\delta_{T^j c}-\delta_{T^j d})=0.
\]
The measure $\nu$ has total variation four since its four support points are distinct. Each other unweighted term has total variation at most four and the sum of the absolute weights is one. Equality in the triangle inequality requires every term after multiplication by its sign to have exactly the four support points and the sign pattern of $-\nu$. To verify this, integrate the sign of $-\nu$ on its four support points, extended by zero elsewhere, against the equality. Each term must attain its upper bound on that test. In particular $(1-U)(\delta_{Tc}-\delta_{Td})=\nu$. The ordered pair $(Tc,Td)$ is therefore either $(c,d)$ or $(d+1/2,c+1/2)$ modulo one. The first case would make $c,d$ both fixed by doubling. In the second case $3(d-c)=0$ modulo one, so $d-c=2/3$, and the doubling congruences give $c=1/6$, $d=5/6$.

The unique solution to $f+f\circ T=\mathbf1_{(1/6,5/6)}$ is $f=\mathbf1_{(1/3,2/3)}$ up to null sets. This indicator solves the identity by direct substitution. The difference of two solutions is invariant under $T^2$ and changes sign under $T$, so it vanishes. Thus in the original angular coordinate every rank component has a pure supported interval and a pure complementary gap on either side, each of the same length as the supported interval. The gap endpoints $u_i,v_i$ belong to the essential support of the other ranks in that colour.

## Complementary half-arcs

If neither colour has a common rank on its support, their supports both have measure at most one half. Since the weights sum to one, the supports then partition the fibre and each has measure one half. Both weights are indicators so the result of the preceding section applies in both colours. A pure supported tile in either colour has two gaps of equal width. Each gap is a maximal pure interval of the opposite colour, by the essential supports at its ends. It lies in one rank component of that colour because the rank on an interval of full support is constant by the single-line interval constancy rule. The equality case applied there gives its two neighbouring intervals of the same width. Starting with any tile therefore gives the exact alternating tiling in both directions.

Its width $w$ is a measurable flow-invariant function of the phase and thus constant on almost every line of the fibre. One may obtain measurability from the rational exhaustion of its rank components used above. Let $p$ be the colour-0 indicator and form the measurable coefficient
\[
b(\xi)=\frac1{2w}\int_0^{2w}p(\xi+u(t))e^{-2\pi i t/(2w)}\,dt.
\]
The tiling gives $|b|=1/\pi$ and $b(\xi+u(h))=e^{2\pi i h/(2w)}b(\xi)$ for each $h$ almost everywhere. A nonzero Fourier coefficient of $b$ on the connected group supplies a character with that flow frequency. Its quotient with $b$ is invariant under the dense flow and hence constant almost everywhere. The phase of the first coefficient determines the cut of a half-interval of the square wave, so the colour indicators on the fibre are the two half-arcs of that character. $\square$
