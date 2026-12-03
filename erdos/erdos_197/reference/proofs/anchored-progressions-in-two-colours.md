# Simultaneous anchored completions in a two-colouring

**PROVED**

For any two-colouring of \(\mathbb N\) with both colours infinite, one colour contains an infinite set \(A\) such that every finite nonempty \(F\subset A\) has arbitrarily large common midpoints \(y\) in that colour. Every \(f\in F\) satisfies \(f<y\), and every \(2y-f\) has the same colour. Consequently at least one colour cannot be decomposed into finite stages such that every monochromatic three-term progression lies in one stage.

## Proof

If there are only finitely many opposite-colour pairs \(a,a+2\), the colouring has period 2 in the tail. Both colours are infinite, so each contains all sufficiently large integers of one parity. Take \(A\) to be one such tail parity class. Every sufficiently large \(y\) of that parity serves for any fixed finite \(F\subset A\).

Otherwise choose increasing \(a_1,a_2,\ldots\) for which \(a_i,a_i+2\) have colours \(C,D\), respectively, for one fixed orientation \((C,D)\). Let \(Y_0\) be the infinite set of \(y\) for which \(y,y+1\) have colours \(C,D\), respectively. If this transition stopped, every term from a sufficiently late occurrence of \(C\) onward would have colour \(C\), contradicting infinitude of \(D\). For each \(i\), discard \(y\le a_i+2\) from \(Y_{i-1}\) and retain an infinite subset \(Y_i\) on which
\[
2y-a_i=2(y+1)-(a_i+2)
\]
has a fixed colour \(E_i\). One colour \(E\) is chosen for infinitely many indices. At those indices take anchor \(a_i\) if \(E=C\), or \(a_i+2\) if \(E=D\). These anchors form \(A\). For a finite subset whose largest index is \(j\), every \(y\in Y_j\) gives a common midpoint \(y\) when \(E=C\), or \(y+1\) when \(E=D\).

The stage containing any anchor of \(A\) would have to contain its infinitely many midpoints. In a putative AP-free enumeration, first fix the entire finite set \(F\). The prefix through its last anchor is finite. Choose a common midpoint above the largest value of that prefix, so every \(f\in F\) precedes it in the enumeration. The midpoint rule gives \(2y-f\prec y\) for every \(f\in F\). If anchors of both colours are prescribed, use the maximum of the two prefix bounds. A newly selected anchor requires taking the bound again before choosing the new witnesses. The numerical inequality \(f<y\) alone provides no information about positions.

In particular, for every integer \(m\ge1\) and real \(\varepsilon>0\), at arbitrarily large midpoints in this colour at least \(m\) predecessors have values in \(((2-\varepsilon)y,2y)\) and are larger than \(y\). Choose \(|F|=m\) and take \(y>\max F/\varepsilon\) as well as above the prefix bound. The predecessors are distinct because their anchors are distinct. \(\square\)
