# Binary phase ranks and doubling for real colour profiles

**PROVED**

Suppose the colour in the joint rank model of `anchored-rank-limits.md` is a deterministic function of the real coordinate alone. For almost every real $x$, the law of its rank $R_x(\xi)$ over the phase group is atomless and its order is a binary order on the $2$-adic residues. The preferences may depend on $x$. For almost every $x$ for which $x,2x$ have the same colour, the entire rank law at $2x$ lies below the rank law at $x$, in the sense that
\[
\mathop{\mathrm{ess\,sup}}_\eta R_{2x}(\eta)
\le \mathop{\mathrm{ess\,inf}}_\xi R_x(\xi).
\]
In particular, at almost every fixed phase, a real stage of positive measure cannot contain a positive-measure set of points together with their doubles.

## Diagonal real coordinates

The law of $(x,\xi)$ weighted by $e^{-x}\,dx\,d\xi$ has an atomless rank marginal. Also for almost every $\xi$, the ranks by colour on the real line are countably valued up to null sets by `atomic-measurable-ranks.md` and the rank-limit progression property. The auxiliary phase coordinate in the rank model is irrelevant because the colour and rank are already determined at each point.

Suppose the conditional law of $R_x$ over phases has an atom on a positive-measure set of $x$ in one bounded real band of one colour. An atom of a probability law is its quantile for every quantile level strictly inside the jump in its cumulative distribution. Hence, restricting to a positive-measure set of $x$, we can select a measurable atom $v(x)$ via one fixed rational quantile. We can also require its mass to be bounded below by a fixed positive number. The selection $v(x)$ has atomless law on this set of $x$. Otherwise the atom with positive conditional mass at a common value would give an atom in the joint rank marginal. On the other hand the set of pairs $(x,\xi)$ with $R_x(\xi)=v(x)$ there has positive measure. By Fubini some real sections at fixed $\xi$ have positive measure, and the rank on each such section has atomless law since it equals $v(x)$. This contradicts the countable rank levels at almost every phase. Thus the phase law at almost every $x$ is atomless.

The phase progression property holds for almost every $x$ with the three real coordinates all equal to $x$. To verify this, take three strictly ordered dyadic rank bins of one colour on a bounded band, with indicators $F_1,F_2,F_3$ in the limit. The nonnegative integral of
\[
F_1(x-h,\xi) F_2(x,\eta) F_3(x+h,2\eta-\xi)
\]
over $(x,\xi,\eta)$ vanishes for almost every $h$ by the triple formula. It is continuous at $h=0$ by translation continuity in the real coordinate in $L^1$. For the third factor, the phase change $\xi\mapsto2\eta-\xi$ at each fixed $\eta$ preserves Haar measure. Therefore the integral also vanishes at zero. Countably many separated bins and real bands suffice. At almost every $x$ the whole phase fibre belongs to its real colour, so `binary-limiting-phase-order.md` now applies to its atomless rank. In particular $R_x$ is almost everywhere a function of the $2$-adic residue coordinate alone. Its binary order at this $x$ can differ from that at other real coordinates.

## Anchored separation across doubling

For almost every $x$ of colour $C$ with $2x$ also of colour $C$, the anchored inequality gives
\[
R_{2x}(2\xi-f\delta)\le R_x(\xi)
\]
almost everywhere in phase for every fixed anchor $f$ of colour $C$. Both conditional colour weights are one. We can require the inequalities simultaneously because there are countably many anchors. Pass to the $2$-adic coordinate, where the image of $f\delta$ is the integer $f$. The anchors of $C$ are dense in $\mathbb Z_2$, since that colour occurs in every residue class of every power of two.

Fix a rational threshold $t$ and let $P$ be the set of $2$-adic phases where $R_x<t$ and $Q$ the set where $R_{2x}>t$. The integral of $\mathbf 1_P(\xi)\mathbf 1_Q(2\xi-f)$ vanishes for every anchor. As a function of $f\in\mathbb Z_2$ it is continuous. The absolute change is bounded by twice the $L^1$ change of the translated indicator of $Q$, since doubling pushes Haar measure onto half the group with density two. The zero integrals thus extend to all $f\in\mathbb Z_2$. Averaging over Haar measure of $f$ gives $|P||Q|=0$. This holds at every rational threshold, which gives the asserted separation. A tie can occur only at a common boundary value and the two phase laws have no atoms. In particular for almost every $x$ with $x,2x$ of one colour, $R_x(\xi)>R_{2x}(\xi)$ for almost every phase. Fubini excludes a positive-measure same-stage double set on almost every fixed phase. $\square$
