# Reflection cycles with comparisons across gaps

**PROVED**

Let $T>1$ and $0<a_0<a_1<\cdots<a_m=Ta_0$. The runs $I_{i,t}$ have real endpoints $T^t a_i,T^t a_{i+1}$ and colours determined by $i$. Assign the integers at endpoints arbitrarily. Use the interior integers of each run in the comparisons below.

There are two kinds of edges, both between runs of the same colour. A bridge edge in either direction is allowed when two disjoint real runs have gap less than the width of at least one of them. A reflection edge from a source to a target is allowed if the open doubled source overlaps the open target, or if the doubled left endpoint of the source equals the right endpoint of the target. The edges repeat under multiplication by $T$.

Suppose there is a directed cycle of run types that uses a reflection edge. Then its colour is nonpermutable.

## Proof

For a putative enumeration, use the residue classes $P_j(I)$ in `asymptotically-geometric-runs.md`. The class $P_j(I)$ is the choice of the early parity successively inside the preceding residue, starting at $P_0(I)=\mathbb Z$. Use a fixed finite depth, so every comparison from the interval-order lemma within one of these residues needs only a fixed margin from the endpoints.

Consider a bridge between two runs $I,J$, with $J$ the reference run whose width exceeds the gap. After reversing the numerical axis if necessary, $J$ is the higher interval. The integer widths and gap differ from their real counterparts by bounded amounts. On multiplying the two runs by $T^t$, the width of $J$ minus the gap and the widths of $I,J$ grow as positive multiples of $T^t$. Choose $s=\lfloor\delta T^t\rfloor$ for a fixed sufficiently small $\delta>0$. The $s$-wide window between $s$ and $2s$ below the top of $I$ and the window between $s$ and $2s$ above the bottom of $J$ have the bridge property proved in `asymptotically-geometric-runs.md`. A common bridge midpoint can be chosen between $2s$ and $3s$ above the bottom of $J$. Both of its reflections of points in the two windows lie in $J$ with growing margins.

That proof gives agreement of the residue choices of $I,J$ through every fixed depth for all sufficiently large $t$. In either window a point of $P_{j+3}\setminus P_{j+4}$ precedes a point of $P_j\setminus P_{j+1}$ in the other. The reversal of the numerical axis preserves arithmetic progressions and the order comparisons. Its residue classes translate back to the same original residue choices, since the first differing digit of two points is preserved under negation and an adjacent comparison still identifies the early residue.

Consider a fixed bridge path of $e$ edges, allowing either direction at each edge. All its runs eventually share the residue choices through depth $5e+6$. In the first run every point of $P_{5e+2}$ precedes every point of late parity in the last run, with fixed sufficient endpoint margins. Induct on $e$. For $e=0$ this is the interval-order lemma. For $e>0$, compare the starting point to one of $P_{5e}\setminus P_{5e+1}$ in the starting window, then across the first edge to a point of $P_{5e-3}\setminus P_{5e-2}$ in the other window. Apply induction to the rest of the path. Each intermediate window has growing length and margins. This also works when the starting point belongs to an earlier residue of greater depth, since the residues are nested.

Cyclically start the walk at a reflection edge. Partition it into segments consisting of a reflection edge $I\to J$ followed by some number of bridge edges from $J$ to the initial run $K$ of the next segment. Use a common depth $D$ and margin $M$ sufficient for all these bridge paths. For each relevant run $I$ write $r(I)$ for the maximum enumeration position of the points in its own $P_D(I)$ with those margins. The finite set over which the maximum is taken is nonempty at large scales.

Fix two consecutive anchors of the colour, both greater than $4M+2^{D+2}$. They exist since the colour contains long runs. For a reflection edge and a sufficiently large scale, take the anchor $f$ of the late parity of $J$. Choose a source $y$ in $P_D(I)$ with margins at least $M$ and with $z=2y-f$ in $J$ at margins at least $M$. With strict interior overlap, a positive-length real interval of choices scales up with margins tending to infinity. In the contact case choose $y$ between $M+1$ and $M+2^D+1$ above the left endpoint of the source. The bound on $f$ puts $z$ more than $M$ below the right endpoint of the target. Its distance from that right endpoint is bounded, and the target width tends to infinity. These choices work for each edge in the finite walk.

The anchor $f$ precedes $y$ because $y$ escapes every finite prefix. Thus $z\prec y$. Along the bridge path from $J$ to $K$, used in reverse, all the points counted by $r(K)$ precede $z$ of late parity. Hence $r(K)<r(I)$. Over a closed walk of displacement zero this contradicts strict order. For a positive displacement, repeat the walk at its shifted turn index to obtain an infinite decrease in positions. $\square$

## Reducing a negative displacement

The connected components of the undirected bridge graph on the entire real line of runs are contiguous in the sequence of runs of the given colour. Indeed, if a bridge joins two runs and a third lies between them, then the third also has a bridge to the endpoint whose width exceeds the original gap. The new gap is strictly smaller. Thus any bridge path crossing over an intermediate run puts that run in the same component.

Each reflection edge stays in its component or moves to a numerically higher component. The target run cannot be below the source, since its upper endpoint must reach at least the doubled lower endpoint of the source. If the lift of a type cycle has negative displacement, it ends in a run numerically below the one where it started. The contiguity of components and the nondecrease along reflection edges force the entire lifted walk to stay in one bridge component. Take one reflection edge in it and use an undirected bridge path from its target back to its source. This yields a finite closed walk of displacement zero to which the comparison argument applies. $\square$
