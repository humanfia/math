# Rank profiles when both colours have full conditional support

**PROVED**

In the setting of `anchored-rank-limits.md`, suppose $p_C(x,\xi)>0$ for almost every $(x,\xi)$ for each colour $C$. Then $r_C(x,\xi)=R_C(\xi)$ almost everywhere, with one binary preference tree per colour on the $2$-adic phase residues.

## Proof

Fix one colour. Every rank bin containing $r_C(x,\xi)$ has positive conditional mass there, ignoring the rank endpoint null sets in `measurable-rank-limit.md`. Hence the limiting three-term count formula excludes strict rank monotonicity at independent phases. We can use this rank throughout the full domain, since the set where the colour lacks support is null and each of the three input maps preserves null sets under pullback. Also the pushforward of $e^{-x}\,dx\,d\xi$ by $r_C$ has no atoms. Weighting this measure by the strictly positive $p_C$ preserves its null sets, and the resulting rank law is dominated by Lebesgue measure by the rank marginal bound.

Apply the phase translation and swap argument from `measurable-rank-limit.md` to this rank, for every term in the fixed colour. For almost every real pair and almost every shared phase, the midpoint rank must be strictly above both endpoint ranks or strictly below both, unless all three ranks agree. In this application the absence of atoms in the integrated rank law ensures that two ranks agree with probability zero at independently sampled points. In the adjacent-tie case the swap of the phases at the tied pair can therefore choose the strict orientation that continues towards the third rank. The positive conditional mass at all required phase points supplies the contradiction to the independent-phase condition.

The real interval constancy proof in `atomic-measurable-ranks.md` now shows that for almost every phase the rank is constant on each bounded real interval. Overlapping intervals give the same constant on the positive reals. Define $R_C(\xi)$ using the integral of the rank over $(1,2)$. Its Haar law is atomless by the joint bound above. The independent-phase progression constraint on any positive-measure family of real progressions in $(1,2)$ gives the progression constraint for $R_C$ on the full phase group. `binary-limiting-phase-order.md` applies and gives the claimed binary preferences and separating rank thresholds. $\square$
