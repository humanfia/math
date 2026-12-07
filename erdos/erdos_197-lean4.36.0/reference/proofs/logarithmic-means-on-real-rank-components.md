# Logarithmic means on bounded real rank components

**PROVED** conditional on the dense-real-support and angular layer results.

Let $I=(a,b)$ be a bounded interval with $a>0$ and put $T(x)=2x-a$ on its left half and $T(x)=2x-b$ on its right half. If a bounded measurable function $f$ satisfies $f+f\circ T\le0$ almost everywhere, then
\[
\int_I f(x)\,\frac{dx}{x}\le0.
\]
Equality implies $f=0$ almost everywhere. Consequently in a rank model each such bounded maximal interval of one common colour-$C$ rank throughout the positive support over an ordinary residue has mean colour-$C$ weight strictly less than one half for logarithmic measure.

## A positive test density

Normalize the interval to $(0,1)$, write $A=a/(b-a)>0$ and $h(t)=1/(A+t)$, and let $Tt=2t\pmod 1$. Its transfer operator on Lebesgue measure is
\[
Lf(t)=\tfrac12\big(f(t/2)+f((t+1)/2)\big).
\]
It satisfies $\int Lf\,g=\int f(g\circ T)$. Write $h_n=L^nh$ and $\Delta_n=h_{n+1}-h_n$. The formula
\[
h_n(t)=\sum_{j=0}^{2^n-1}\frac1{2^n A+j+t}
\]
is the Riemann sum for the integral of $h$ with mesh $2^{-n}$. The error is uniformly $O(2^{-n})$ since $h$ has bounded derivative. In particular the series in
\[
k(t)=\tfrac12\left(h(t)-\sum_{n\ge0}(-1)^n\Delta_n(t)\right)
\]
converges uniformly and $k+Lk=h$ by telescoping.

We show $k$ is strictly positive. The integral representation of a reciprocal gives
\[
\Delta_n(t)=\int_0^\infty
\frac{e^{-t s/2}+e^{-(t+1)s/2}-2e^{-ts}}{2(1-e^{-s})}
\left(e^{-2^n A s}-e^{-2^n(A+1)s}\right)\,ds.
\]
For example write $\Delta_n=L^n(Lh-h)$, substitute the Laplace integrals for the three reciprocals in $Lh-h$, and sum the geometric progression in the preimage index. For each $s>0$ the nonnegative sequence in the last parentheses is unimodal in $n$, since $e^{-A v}-e^{-(A+1)v}$ first increases and then decreases in $v>0$. An alternating sum over any finite initial part of a nonnegative unimodal sequence has absolute value at most its maximum. Integrate the alternating sums of the indicators of its superlevel sets, each an interval of integers, to see this. Here the maximum is at most $e^{-As}$.

Put $q=e^{-s/2}$. The first factor of the integrand has absolute value
\[
\frac{q^t|1+q-2q^t|}{2(1-q^2)}\le\tfrac12 q^t
\]
because $q\le q^t\le1$ for $0\le t\le1$. Bounding each partial alternating sum with this integrable majorant gives
\[
\left|\sum_{n\ge0}(-1)^n\Delta_n(t)\right|
\le \frac1{2A+t}<\frac1{A+t}.
\]
Thus $k>0$. It follows that $\int h f=\int k(f+f\circ T)\le0$. Equality forces $f=-f\circ T$, hence $f=f\circ T^2$. The map $T^2$ is ergodic for Lebesgue measure, by the Fourier coefficients of invariant functions. Its invariant $f$ is constant and the sign equation makes it zero.

## Applying the test to real components

Write $p_C(x,s)$ for the colour weight on the entire ordinary fibre. Select any common rank fields over an ordinary residue and a positive-measure set of its real layers by rational quantiles of the layer rank law. The following two details justify using these selections.

- At each layer where the rank in $C$ is common and the colour has positive weight, write $R_C(x,s)$ for the rank. At almost every $s$ this function on its real domain is countably valued up to null sets. Otherwise discard all atoms of its law on bounded bands and take a positive-measure diffuse part. At almost every full phase over $s$ the supported ranks in the real coordinate are countably valued by `atomic-measurable-ranks.md`. The agreement of this countable field with the diffuse layer field has zero real measure. Fubini contradicts the positive integrated support of $C$ on the diffuse part.
- The countable quantile selections $R(s)$ of positive real level mass have atomless laws as functions of ordinary residue. A rank atom would give positive integrated rank mass by averaging on their positive-weight real levels. Thus `dense-real-support-on-ordinary-residues.md` gives the same-residue tie comparison simultaneously for all the selections. In particular a positive projected mass of a differing reflected rank at real coordinate $2y-z>0$ forces $p_C(y,s)+p_C(z,s)\le1$ when both reference layers have the chosen rank on their supports. Equality with both means strictly between zero and one is excluded there.

For each colour define the open region $O_C(s)$ of real coordinates lying in a neighbourhood on which every positive colour-$C$ support on the ordinary fibre has one common rank. Its components in the real coordinate have unique ranks and are disjoint because the real colour support on the fibre is dense by `dense-real-support-on-ordinary-residues.md`. The region and components are measurable by rational interval tests. At almost every real coordinate where $p_C(x,s)\ge1/2$ and the rank is common on that layer, the point belongs to $O_C(s)$. Indeed in the selected rank level $T$ where this weight bound holds, tied references from $T$ have sum at least one and both means positive. They pin all reflected supports in $C$ to the chosen rank, using the equality exclusion when both are one half. At every density point of $T$ the reflected convolution is positive, and its open positive region lies in the corresponding rank component up to null sets. Bounded exhaustion and countable level selections suffice. In particular outside $O_C(s)$ the projected weight is at most one half, since a weight above one half forces a common rank at the layer by the angular layer bound. If the weight is exactly one half outside $O_C(s)$, the angular rank is noncommon there up to null sets.

Take a finite component $I=(a,b)$ with $a>0$, with rank $R(s)$. Beyond either endpoint there is positive measure of real coordinates with positive projected mass of a different rank in $C$, arbitrarily close to the endpoint. For a generic such coordinate $t$, the tie comparison gives $p_C(y,s)+p_C(2y-t,s)\le1$ almost everywhere when both reference coordinates lie in $I$. Approach each endpoint through these generic coordinates and use $L^1$ translation continuity on compact inner intervals. The two limiting inequalities are exactly $f+f\circ T\le0$ with $f=p_C-1/2$. The positive test density proves the logarithmic mean bound. Equality would make the weight one half almost everywhere on $I$, and the strict tie comparison at this sum would extend the component throughout the positive part of $2I-I$. This contradicts maximality of $I$. $\square$
