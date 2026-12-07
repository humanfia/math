# Reflection and finite-pattern transfer

**PROVED**

For a record \(w\) of a valid enumeration of an infinite set \(S\subseteq\mathbb N\), its prefix \(R_w\) before \(w\) satisfies \(2w-R_w\subseteq\mathbb N\setminus S\). In a two-class solution, every finite subset of either colour has infinitely many reflected copies \(c-F\) in the other colour with even \(c\). The two colours have equal maximal run lengths, both have infinitely many adjacent pairs, and they have equal upper Banach density.

## Proof

For each \(a\in R_w\), one has \(a<w\) and the reflected value \(2w-a>w\). If the reflected value belonged to \(S\), it would have to follow \(w\), giving an increasing progression. Records occur infinitely often in an enumeration of an infinite subset of positive integers. All sufficiently late records have a given finite subset \(F\subseteq S\) in their prefix, giving the transfers with \(c=2w\). For nonempty \(F\) these copies have distinct minima and escape to infinity. The empty subset satisfies the inclusion for every \(c\).

If either colour has an adjacent pair, transfer it to obtain infinitely many pairs in the other colour and use one of those pairs for the reverse transfer. If neither colour has an adjacent pair, the colouring is the parity colouring. Its odd class is an affine image of \(\mathbb N\) and is not permutable, because an enumeration of \(\mathbb N\) with first term \(a\) and first subsequent term \(y>a\) has \(2y-a\) later than \(y\). So this second case cannot occur in a two-class solution.

For any length \(N\ge1\) and any interval of \(N\) consecutive positive integers, let \(F\) be the set of its points having the first colour. If \(F\ne\varnothing\), reflection at a sufficiently late record places an equal number of points of the other colour within a reflected interval of length \(N\) lying in \(\mathbb N\). The maximum number of points of the second colour in a length-\(N\) interval is therefore at least the first colour's maximum. Reverse the colours to get equality. Full runs of length \(N\) consequently occur in both colours or in neither, proving the run-length assertion. Taking the limit of the equal length-\(N\) maximal proportions gives equality of upper Banach densities. The limit exists by subadditivity of the maximum counts. Each density is at least the other colour's upper asymptotic density, by taking intervals starting at 1.
