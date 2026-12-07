# Mean weights on bounded angular rank components

**PROVED** conditional on the maximal model and the averaged weight comparisons.

In a maximal model, if both ranks are real-independent at almost every full phase over a positive-measure set of ordinary residues, the common-rank obstruction applies. The intermediate result is that on an ordinary fibre with no common rank in colour $C$, the conditional mean of its dilation-averaged weight is less than one half, provided almost every phase on that fibre with weight at least one half is real-independent in that colour. The arguments apply almost everywhere on the ordinary residues.

## Using the averaged comparisons on the maximal model

Let $M$ be maximal as in `maximal-real-rank-stability.md`. Use the recurrent descendant and the weights $m_0,m_1$ on its retained phase group from `dilation-averaged-phase-weights.md`. In this note an angular rank refers to the real-independent rank in $M$, on the measurable domain where it exists. The comparison used below is the following. Take an atomless field $R(\kappa)$ on the kernel of an angular chart. If two reference phases on the same line are real-independent in $C$ with rank $R(\kappa)$, and $C$ at the reflected phase in $M$ fails to be real-independent with that same value, then
\[
m_C(u(t)+\kappa)+m_C(u(s)+\kappa)<1
\]
for almost every such reference pair and kernel phase. The reflected angle is $2t-s$.

Indeed, in the descendant the two references have rank $F_C(R(\kappa))$, where $F_C$ is the monotone cumulative rank renormalization. If colour $C$ fails to be real-independent in $M$ at the reflected phase, maximality excludes full-phase stability at almost every lift above it in the descendant. The descendant's conditional colour-$C$ law over that phase therefore has positive support away from the relabelled reference value. If $C$ is stable there with a different value in $M$, this difference is preserved almost everywhere. The pushforward by $F_C$ of each of the stable rank fields has atomless law by positive support on wide bands and the integrated rank bound. The maximal intervals on which $F_C$ is constant and which contain two different points are countable. The preimages of their common values can be discarded simultaneously in both rank fields, since the pushforward laws have no atoms. This makes the old rank comparison strict in the rescaled ranks. In either case the same-kernel adjacent-tie test and the strict part of the averaged weight comparison give the inequality. The selected rank fields used here are the countable rational quantiles of the angular stable-rank laws from `joint-stability-at-ordinary-residues.md`. Each has atomless law over its selection domain. They exhaust the positive-measure angular levels on almost every line. The comparisons with them can be imposed simultaneously. All the marginal phase coordinates of the reflected tests have absolutely continuous laws in the charts, by the substitution from the reference angles to one reference and the reflected angle.

## The ends of a bounded component

On a generic unwrapped line let $I=(a,b)$ be a maximal open interval on which the colour-$C$ rank is real-independent with one fixed value almost everywhere. Suppose both endpoints are finite. Write $m(t)=m_C(u(t)+\kappa)$. In every interval immediately outside either endpoint of $I$ there is positive measure of phases where the same rank fails. For almost every such failed anchor angle $h$ the inequality
\[
m(t)+m(2t-h)<1
\]
holds for almost every $t$ with $t,2t-h\in I$, by the preceding argument and Fubini. Approach $a$ and $b$ separately through eligible anchor angles. Local translation continuity in $L^1$ and exhaustion by compact inner intervals yield
\[
m(t)+m(2t-a)\le1\quad (a<t<(a+b)/2),
\qquad
m(t)+m(2t-b)\le1\quad ((a+b)/2<t<b)
\]
almost everywhere. Integration first on each half and then addition gives $2\int_I m\le |I|$. Equality makes both displayed inequalities equalities almost everywhere. The map $T$ that doubles the normalized position in $I$ modulo one would then satisfy $m+m\circ T=1$. Hence $m=m\circ T^2$ almost everywhere. Doubling squared is ergodic on the interval with endpoints identified, for instance by the Fourier coefficients of an invariant square-integrable function. Therefore $m=1/2$ almost everywhere on $I$. The strict inequality for failed anchors now prohibits every failure up to null sets on $2I-I$. Indeed for each point of that open interval there is a positive-measure set of pairs of references in $I$ with that reflected angle. This extends $I$ and contradicts its maximality. Thus the mean on each bounded component is strictly less than $1/2$.

## Averaging over a connected fibre

If the connected group is trivial, any existing real-independent rank is already common on its ordinary fibre. Otherwise choose a continuous real homomorphism $u$ with dense image in that group. Let $O_C$ be the set of phases whose angular line contains an interval about the current angle with an almost everywhere constant real-independent rank in colour $C$. The set and its maximal component endpoints are measurable by testing constancy on rational intervals along the line. At almost every point with a stable colour-$C$ rank and $m_C\ge1/2$, the phase belongs to $O_C$. On its angular line such a point is almost surely a density point of the subset of its rank level where $m_C\ge1/2$. For this subset $T$, the convolution $h\mapsto\int \mathbf 1_T(t)\mathbf 1_T(2t-h)\,dt$ is positive at each density point after bounded exhaustion, and is continuous. Both reference weights are at least one half, so the strict inequality for failed anchors gives the common rank almost everywhere on the open positive region of the convolution. Countable level selections and Fubini give the assertion on the fibre.

If there is no common rank in $C$ on the fibre, the components of $O_C$ on generic lines are bounded. For each rational rank bin and the stable domain indicator, the positive and negative time means along the dense real flow converge almost surely to their fibre means along a common subsequence of lengths. One can obtain the subsequence from $L^2$ convergence of these averages by the Fourier characters and square summability, applied simultaneously to the countably many tests. A constant-rank half-line would then force the stable domain to have full measure and its conditional rank law to be a point mass. This gives a common real-independent rank on the fibre.

For $\xi\in O_C$ write $I_\xi$ for its bounded rank component in time coordinates based at $\xi$. Haar invariance and Tonelli give
\[
\int_{O_C}m_C(\xi)\,d\mu_s(\xi)=
\int_{O_C}\frac{1}{|I_\xi|}\int_{I_\xi}m_C(\xi+u(t))\,dt\,d\mu_s(\xi),
\]
where $\mu_s$ is the conditional Haar law on ordinary residue $s$. In the double integral change the base phase to $\xi+u(t)$ at fixed $t$. The new component has the same length and contains $-t$, so integration of its reciprocal length over the component gives one. The right side is less than $\mu_s(O_C)/2$ if this measure is positive. Outside $O_C$ any phase where $m_C\ge1/2$ is unstable in $C$, apart from a null set. Under the stated hypothesis the mean over the entire fibre is therefore strictly less than $1/2$.

## Two stable ranks almost everywhere on a fibre

Suppose a positive-measure set $A$ of residues has both ranks real-independent at almost every full phase on its fibre. Since $m_0+m_1=1$, the fibre bound gives at least one common rank on almost every fibre over $A$. Restrict to a positive-measure subset $A_C$ with a common rank in one colour $C$. Its rank field $R_C(s)$ is atomless on $A_C$ by the integrated rank bound and positive colour support. Both the common-rank property and the selected value are measurable by the conditional rank measures.

For a pair of such residues with $R_C(s)<R_C(t)$, the independent fixed-anchor comparison gives colour-$C$ weights of sum at most one at real layers $y,2y$ for almost every compatible phase pair in the recurrent descendant. The rank inequality survives rescaling by the atomless rank law, as in the first part of the proof. Integrate over moving cosets $q,2q$ and the independent full phases in those cosets conditional on the two ordinary residues. The ordinary residue is independent of the moving coset since the closure of the integer shift group projects onto the ordinary residues. Doubling preserves Haar measure on the moving quotient. Thus the two phase marginals are the respective full conditional residue laws. Transport the inequality to the invariant dilation average as in `dilation-averaged-phase-weights.md`. With $\bar m_C(s)=\int m_C\,d\mu_s$ this gives $\bar m_C(s)+\bar m_C(t)\le1$ for almost every ordered residue pair with increasing ranks. Almost every pair has distinct ranks and the sum is symmetric in the residues, so the inequality holds for almost every pair in $A_C^2$. It implies $\bar m_C(s)\le1/2$ for almost every $s\in A_C$, since a positive-measure set of larger means would give pairs with larger sum. Consequently $\bar m_{1-C}(s)\ge1/2$ there. The fibre bound gives a common rank in $1-C$ as well, since its stable domain has full measure there. Both common fields have atomless rank laws on $A_C$, and `common-ranks-on-measurable-residue-sets.md` gives the contradiction. $\square$
