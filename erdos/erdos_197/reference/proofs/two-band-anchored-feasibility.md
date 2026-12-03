# Feasibility for two separated bands of reflections

**PROVED**

Let \(F\subseteq[1,H]\) be a finite set with a prescribed AP-free order. Let \(L\subseteq[P,P+D]\) and \(U\subseteq[2P-H,2P+2D]\) be sets of integers, with \(D\ge0\) and \(P>2H+3D\). Then \(F\cup L\cup U\) has an AP-free order beginning with the prescribed prefix \(F\). It satisfies every forced one-anchor comparison within \(L\cup U\).

The distances between each pair of blocks exceed both of their widths. For \(L,U\) the gap is at least \(P-H-D>H+2D\). The gaps between \(F,L\) and \(F,U\) are at least \(P-H\) and \(2P-2H\), respectively. Thus an AP using more than one block cannot have two terms in any one block, since the intrablock step would be smaller than the step crossing the gap. A crossing AP has one term from each block, with numerical midpoint in \(L\). Take the order of \(F\) followed by an AP-free binary-digit order of \(U\), then one of \(L\). Every crossing AP has its midpoint last, proving the claim. This applies to each colour separately and allows the band widths to grow with \(P\). \(\square\)

For one fixed anchor \(f\) there is also a feasible order for arbitrary finite \(W\subseteq(f,\infty)\), even without the band assumption. Compare the binary digits of the nonnegative values \(w-f\), putting digit 0 first, including the value 0 for the anchor itself. This puts the anchor first, preserves AP-freeness, and places \(2(w-f)\) before \(w-f\) whenever both occur. A single collision pair supplies one anchor in each colour, so this applies to either side of that collision for any window size.
