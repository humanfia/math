# Run-contiguous enumerations fail for finite log-periodic two-colourings

**PROVED**

In any log-periodic two-colouring with finitely many alternating positive-length arcs per period, at least one colour has the following restriction. In a valid enumeration of that colour, infinitely many of its runs cannot occupy an unbroken segment of positions.

## Proof

Use real runs in the positive values, obtained by exponentiating the consecutive log arcs. The finite list of real run lengths repeats after multiplication by \(2^p>1\). Hence some successive real run lengths increase strictly from left to right. Designate the increasing pair as \(G,J\) and let \(I\) be the run immediately before \(G\). Then \(I,J\) share a colour. Their widths and the gap between them all grow by a factor \(2^p\) on moving one period to the right.

The length of \(J\) exceeds the length of \(G\). At the limiting choice of \(x\) equal to the right endpoint of \(I\) and \(y\) equal to the left endpoint of \(J\), \(2y-x\) is strictly interior to \(J\). Thus some \(x,y,z\) strictly interior to \(I,J,J\) satisfy \(x+z=2y\). Choose short open intervals about \(y,z\) inside \(J\) such that every pair of choices gives \(2y-z\) in the interior of \(I\). Choose these intervals with positive margins from all the relevant endpoints. After scaling by \(2^{tp}\), for large \(t\) each can supply an integer in any prescribed residue class modulo 4, and the resulting integers lie in the trimmed runs.

If both integer runs \(I,J\) at such a scale occupy unbroken segments of positions, either all of \(I\) precedes all of \(J\), or the reverse. In the first case choose \(y\) in the early mod-4 class of \(J\) and \(z\) of its late parity. The interval-order lemma gives \(y\prec z\), and thus \(x\prec y\prec z\). In the second case choose \(z\) in the early mod-4 class and \(y\) of late parity. This gives \(z\prec y\prec x\). Both are forbidden. At every sufficiently large period, at least one of the two same-colour runs fails to occupy an unbroken segment. Each run appears in only finitely many of the chosen pairs, proving the claim.
