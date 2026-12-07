# Corrections to the informal proof

Where the formalization departs from `docs/proof.md` or fills a gap in it. Section numbers
refer to that document. None of these changes alters the theorem.

## §1: Drift adjustment versus exact frequency retention

Arbitrary additional frequency sequences can enter the informal proof's construction
after drift adjustment. Preserving prescribed sample coordinates *unchanged*,
as in the conclusion `projectPhase coordinate (frequency index) = prescribed (subsequence index)` of
`exists_subsequence_three_term_correlation_limit`, is stronger. It requires the scaled norm of each
finitely supported integer combination to tend to zero or to infinity
(its hypothesis `HasPhaseRateDichotomy`). For example, the circle frequency $1/N$ has scaled
norm $N\lVert 1/N\rVert$ tending to $1$ as $N\to\infty$. It can be adjusted
by removing its finite real drift but cannot be supplied unchanged to this
exact-projection interface.

This does not refute the informal proof. Verify the dichotomy where exact retention is
used: fixed Bohr frequencies are constant, so each combination has norm zero
or a fixed positive norm. For a fixed positive dilation, multiplying the
original scale by the dilation factor preserves both branches. For a moving
dilation, choose sufficiently late original samples on each row. For a common
descendant, test each integer combination only once available in the ascending
phase factors, and choose late samples so the first finitely many available
tests all meet the shrinking zero threshold or growing divergence threshold,
according as the combination is a relation or not. Choose the same samples
for the frequency bounds, weak law tests, and shift constraints.

## §1: Concrete phase group and ambient Haar tests

The Haar producer uses a closed subgroup of the product of circles: intersect the
kernels of the integer combinations whose adjusted scaled norm tends to zero. On
every bounded positive real window, the sampled phases satisfy any finite list of
these kernel conditions to an error tending to zero. Compactness then implies that
any character trivial on the subgroup has a normalized sample average tending to one
on the unit window. The divergent branch would force this average to zero, so the
subgroup detects exactly the original rate relations.

Push normalized Haar measure of the subgroup into the product of circles. On compact
real slabs use monomials times phase characters rather than real interval indicators:
the weighted geometric-sum estimate controls divergent modes, and Riemann sums give
the surviving modes. Uniform approximation extends these tests to all continuous
compactly supported tests. This uses the input sequence without another extraction and
does not prove either the weighted label limits or the three-term count formula.

## §1: Cyclic modulus for real scales

The informal proof uses modulus $2^l N_j$. For a positive real scale $N_j$ and fixed
integer `length` $L$, the formalization uses $M_j=\lceil L N_j\rceil+1$.
It is a positive integer, and `tendsto_progressionModulus_div` bounds $M_j/N_j$
between $L$ and $L+2/N_j$, so it tends to $L$. The Fourier coefficients still
use normalized cyclic counting measure. The exact conversion back to the
real-scale pair count multiplies the cyclic average by $(M_j/N_j)^2$;
this factor tends to $L^2$, the informal proof's factor when $L=2^l$.

For labels with a common upper support bound $b$, choose $L>4b$.
`four_mul_lt_progressionModulus` puts every supported integer entry in
$[0,M_j/4)$. The reflected integer $2m-n$ then lies in $(-M_j/4,M_j/2)$.
Its difference from any supported third entry has absolute value less than
$M_j$, so congruence modulo $M_j$ is equality. In particular, a negative
reflection cannot wrap into the support.

## §1: Removing the positive cutoff on one extraction

For each original label, add to the same countable family the label times a
continuous real cutoff at every level $\varepsilon_k=1/(k+1)$. The multiplier
is zero through $\varepsilon_k/2$, one from $\varepsilon_k$ onward, and linear
between. Each cutoff label has support bounded away from zero. Keep the
original labels in the weak extraction and retain the ranked Fourier
frequencies for the cutoff labels before selecting the subsequence. Separate
extractions for different levels do not justify the count for the originals.

Testing a cutoff label against a compactly supported continuous function is
the same as testing the original label against that function times the
multiplier. Uniqueness from these tests identifies the cutoff density almost
everywhere with the original density times the multiplier. Restrict the
original density to its real support band to obtain a pointwise supported
representative. Substitution at the reflected third site preserves these
almost-everywhere identities: for almost every fixed midpoint, reflection of
the first site preserves Lebesgue measure and the Haar law on the phase
subgroup. This does not require doubling to preserve Haar measure.

The continuous-cutoff count lies between the sharp-cutoff count at
$\varepsilon_k$ and the uncut count. The finite truncation bound therefore
controls the difference uniformly as the scale grows. Dominated convergence
removes the cutoff from the corresponding integrals. This argument still
requires the positive-cutoff count limits for all $k$ on the same extracted
sequence and with those same densities; it does not prove them.

## §11: Extreme invariant law

The informal proof obtains an extreme law by successively maximizing countably many
separating tests. The Lean proof uses the compact image of the invariant
probability laws under all bounded continuous test integrals. These tests
separate the measures, and the integral sends a mixture of measures to the
same mixture of test values. An extreme point of the compact image therefore
pulls back to an extreme invariant law. Mathlib's extreme-point criterion
then gives ergodicity. This replaces only the extreme-law construction;
the compact dilation state space and its dynamics are separate inputs.

## §2: Flow-line transfer by product Haar

The flow-section proof uses Haar on the full product of the real
coordinate and the model's phase subgroup, rather than a chart over the
kernel of a normalized character. For fixed time inputs, translate the two
independent sites by their flow offsets; the reflected site then translates
by twice the middle offset minus the first. All three supports require a
positive real coordinate and positive colour weight. The restricted Lebesgue
and exponential product laws have the same null sets on the positive axis.
The model's atomless rank marginal and conditional Dirac law give null fixed
rank levels, including after translation, and thus both adjacent tie tests.
The Haar swap yields the common-site assertion, and joint measurability and
Fubini put the common sample before the time-pair quantifier. This argument
does not require nonzero character frequency or angular rank atomicity.
It supplies the flow rule only, not the §5 packing bound.

## §2–§5: Finite grids replace continuous extraction for rank atomicity

The §5 proof uses a direct proof of the real rank atomicity invoked
from §2. It keeps the density-point rescaling and CDF normalization of a
hypothetical diffuse part. It replaces the subsequent continuous Fourier
extraction and the compact atomless-rank obstruction by a finite-grid argument.
This changes the proof, not the packing or equality statement.

Sample grids $a+ib/2^{13}$ on a box of mass $1/256$. Near-full support leaves
good grids of mass at least $3/1024$. Distinct site-pair maps are nonsingular,
so the strict avoidance rule and absence of rank ties hold at the finitely many
tested pairs. Odd-stride comparisons make the rank intervals joining sites
$i$ and $i+2^{13}$ pairwise disjoint for $0\le i<2^{13}$. For each endpoint pair
the map to the two real sites has determinant one. Uniform ranks make the mass
of pairs closer than $1/1024$ at most $2/1024$, leaving mass at least $1/1024$ of
good grids with separation at least $1/1024$. Integrating the disjoint interval
lengths requires $2^{13}/1024^2\le 1/256$, which is false.

The packing proof uses the resulting atomicity on almost every flow line.
At half mass it still proves complementary saturation, the middle-third
structure in each component and the half-arc characterization, including a.e.
rank constancy on its real intervals. Instead of the informal proof's Fourier argument
for the middle third, the proof first uses an open zero gap to bound the jump
set of the periodic indicator by finitely many forward images of interval
endpoints. Counting preimages under doubling then leaves exactly two jumps,
the cycle $\{1/3,2/3\}$ modulo one.

The equality character also replaces a Fourier argument. The closed subgroup
of translations that preserve the support modulo Haar-null sets has preimage
$2w\mathbb Z$ under the dense flow, where $w$ is the tile width. The induced
map from the period circle onto the quotient by that stabilizer has continuous
inverse by compactness and the Hausdorff property. Normalizing that inverse
gives the character and its flow rate $(2w)^{-1}$.

## §3: Fixed anchors and orbit closure (formalized)

The fixed-anchor proof uses the actual enumeration index and the law given by
the product of the exponential measure and phase Haar measure. The affine
pushforward is proved with a positive exponential density and restricted to the
corresponding parity coset. It is not an assertion that the unweighted doubled
phase law equals ambient Haar measure.

The orbit extension first proves the bound for each individual shift in the
closed signed orbit. The actual anchors are dense there by opposite-colour
avoidance. For separated rank/weight rectangles, continuity in measure of
translated target preimages and domination of the weighted pushforward preserve
the null overlap. Countably many rational rectangles detect strict violations;
measurable Fubini then gives the product claim for any s-finite measure supported
on that closure, without requiring translation invariance of that measure. No
continuity of the rank or weight functions is used. The weak-convergence step
for a moving translation uses the weak product law with a moving Dirac mass,
followed by continuous addition. The exponential scaling identity belongs to
the exponential-distribution API.
This is not an annulus bound or a proof of the moving-anchor comparison.

## Moving anchors and wide annuli (§3)

The array extraction keeps the weak ranked law, rational-label counts, both
rank marginals, and both actual adjacent anchor limits on one selected
subsequence. An anchor cutoff includes its own position in the original row
and all values through that position. Point-mass rank laws are obtained from
avoidance and count convergence on these rows, not imported from fixed-row
existence. The replay then applies the two moving-anchor comparisons on that
same model. The general weak-limit extraction handles varying rows, with the
fixed-row result obtained by specialization. The selected-row lemma assumes failure of the uniform bound.

The annulus proof makes the informal proof's contradiction explicit.
An atomic estimate and Portmanteau turn vanishing annulus proportion into
zero colour mass on the open band. The base marginal and complementary
density identity give purity of the other colour. The measurable angular
rank is a normalized integral over the band; real-section constancy and
the Dirac law with the atomless rank marginal justify this representative
and its atomlessness. On the nonempty interval $(\mathrm{lower},
\mathrm{upper}/2)$, both moving-anchor comparisons reduce to inequalities
for that same angular rank. Balance of the two Haar pushforwards makes both
inequalities equalities. To apply the bounded Fourier argument to any
measurable real rank, first normalize it by the strictly increasing map
$(\arctan r+\pi/2)/\pi$ and then transfer constancy back by injectivity.
The Fourier argument uses orthogonality on
nonrepeating doubling orbits, and strict contraction at a torsion orbit
where the actual shift evaluates nontrivially. This forces an almost surely
constant rank, contradicting atomlessness. The uniform bound is chosen before
the enumeration and colour. This proof does not require the §4 affine-preimage extension.

## Two common ranks on ordinary residues (§4, not yet formalized)

The assembly uses the same input-cell count for every error, including for an
edge traversed in reverse. For forward slope $s$ and target slope $2s$, take the
bad mass in each fine output cell as a subset of the bad mass in its chosen
coarse cell. The fine normalization bounds the two Haar errors by $s\eta$
and $2s\eta$. The corresponding empirical rank-bin errors have the same
bounds, but enter the delivered one-edge inequality with coefficient two.
Thus this route allocates $9s\eta\le18\eta$ per edge, rather than the informal proof's
$6\eta$. The same-colour failure event is symmetric in its two output sites;
going backwards does not resample or renormalize the original inputs.

Use the uniform bounds on path and reference counts and the interior-window
threshold to fix the smaller tolerance before selecting the modulus. Budget
both marked entries of each adjacent change, separately from the finitely many
reference failures. This is the planned assembly's budget, not a claim that the
marked tests have been constructed or that the obstruction has been proved.
