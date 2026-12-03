# Dead ends and computational checks

## Local two-rank comparisons on a finite group

The swapped-reference rule and its dilation-averaged weight inequality alone permit two nonconstant rank fields in a group of order five. At residues $0,1,2,3,4$ in that order, take the rank tuples $(3,3,1,2,0)$ and $(2,3,0,1,4)$. Set the weight of colour 0 to $1/2+w/12$ with $w=(-5,-2,-4,5,3)$ and take its complement for colour 1. For a pair $v,w$ in the group, call a coordinate successful if both reflected triples have that coordinate's midpoint strictly extremal or all three ranks equal. Among unordered distinct pairs the first coordinate fails at $01,02,04,12,24$, where the weight sums in colour 0 are strictly below one. The second fails at $13,14,23,34$, where the colour-1 weight sums are strictly below one. At $03$ both succeed. Identical points have no conflict. Direct substitution verifies every pair. This supplies an exact example for the local comparisons on a disconnected group. The argument toward the original problem still needs connected phase geometry and the fixed anchors.

## Limits of the angular tilings

Near-maximal intervals can extend to alternating tiles on a fixed number of neighbouring intervals. Their starting phases can converge in the compact phase group even when the corresponding sets of good kernel phases have measures tending to zero. Compactness then tests the original open pure windows. It gives no comparison with a merely measurable set of opposite supported colour along the limiting orbit. The deterministic half-arc obstruction would need an argument transferring the anchored comparisons to these rare tile families or filling the half-arcs almost everywhere.

A related idea is to restrict the integers to progressions of varying large steps whose phase velocities approximate a prescribed angular line. This can concentrate a colour across many rescaled inputs. Each such progression carries its own restricted enumeration. Small fixed anchors of both colours can disappear or have late relative positions when the step changes. Invoking a fixed-slice obstruction requires separate control of these anchors.

## Origin comparisons with a prescribed pure endpoint

Hausdorff extraction makes two attainable origin limits simultaneously approximable. The midpoint of two positive actual endpoints is positive, giving the exact test in `proofs/pure-origin-middle-comparisons.md` when the midpoint has a prescribed colour and rank. Starting instead with a midpoint $m_j$ and another endpoint $b_j$ may give $2m_j-b_j\le0$. Their real limits at the original scale are both zero and give no margin. An origin version of the angular interval arguments that reflects through a midpoint without prescribed colour needs a separate positivity argument.

## The two rank comparisons along one angular line

The simultaneous comparison of `proofs/overlap-of-full-real-supports.md` does not by itself make one of two rank fields constant along an unwrapped real line. At $t\ne0$ put $k(t)=\lfloor\log_2|t|\rfloor$ and $w(t)=(1+2^{k(t)})^{-1}$. Use the two fields $u=1/2+w/2$ and $v=0$ for $t<0$, and $u=1/2-w/2$ and $v=1$ for $t>0$. Both fields have countably many values. Endpoints on the same side of zero have all three $v$ ranks equal. For endpoints on opposite sides, a negative midpoint has absolute value less than half that of the negative endpoint. Its $u$ rank lies strictly above both endpoint ranks. A positive midpoint lies strictly below both by the same estimate. The zero midpoint is a measure-zero exception. Both fields are nonconstant, so this real-line condition needs additional information from the compact phase and anchor laws.

## Shortest extensions through the least missing value

For two compatible prefixes, fix an unlisted target $n$ and a proposed colour $C$. Let $F$ consist of $n$ and the unlisted values already required to have colour $C$. By `proofs/compatible-ordered-prefixes.md`, one may test reachability by extending only the prefix of colour $C$ using $F$. Reduce $F$ to the least subset $V$ containing $n$ that includes each reflection in $F$ of an old anchor through a value of $V$, and each reflection in $F$ of a value of $V$ through another value of $V$. Restrict any successful extension to $V$. Every reflection in $F$ required by the retained sequence has its midpoint in $V$ and its earlier endpoint old or in $V$, so the reflected value belongs to $V$ and is retained before the midpoint. The restriction still reaches $n$. In particular a shortest successful extension uses only $V$. If a chosen value must precede $n$, its reflection from each old anchor that lies in $F$ must also precede $n$. The search prunes cycles obtained from these comparisons and the internal midpoint rule on the resulting mandatory values.

With `python -B tmp/prefix_extensions.py --rounds 36 --budget 65536`, the best coverage from empty prefixes was 22, with two local searches capped in round 9 and twelve capped in round 10. The run `python -B tmp/prefix_extensions.py --width 128 --warmup 12 --ahead 7 --rounds 24 --budget 32768` allowed twelve initial speculative placements and reached coverage 23. It retained at most 128 states per round and capped three local searches. The method explores extensions of shortest length in each proposed colour after warmup. A longer extension or an extension with additional placements in both colours can change future reachability. The finite coverage counts provide no general bound.

The earlier coverage-23 example in this file has no compatible extension reaching 24. Ordered pairs $(8,16),(7,16),(6,16),(8,18)$ in its first list require $24,25,26,28$ in its second list. In the second list 22 and 23 are already present. Appending 24 requires $25\prec24$ and $26\prec24$. Appending 25 in turn requires $28\prec25$. The progressions $(24,25,26)$ and $(24,26,28)$ require $25\prec26$ and $26\prec28$. These comparisons cycle. This certifies the outcome of `python -B tmp/prefix_extensions.py --seed coverage23 --rounds 36 --budget 65536` with no local cap. To use such cycles for the full problem would require a rule that necessarily brings two anchors before the needed four unlisted values while the other prefix forces all four colours. The current construction depends on the particular finite prefixes.

## Stable colours can alternate across doubled phases

The large angular boxes do not by themselves force a positive-measure set where the same colour is stable at both a phase and its double. For a geometry on the solenoid $\Sigma=\widehat{\mathbb Q}$, use the model $(\mathbb R\times\widehat{\mathbb Z})/\{(m,-m):m\in\mathbb Z\}$. Let $M_k=2^{2k+4}$ for positive integers $k$. Let $E_k$ be the image of $(0,k)\times M_k\widehat{\mathbb Z}$ and put $E=\bigcup_{k\ge1}E_k$. Each $E_k$ is open. Partitioning its real interval into unit intervals and reducing to the fundamental domain shows that it has Haar measure at most $k/M_k$. Thus $E$ has positive measure and its complement has positive measure. Above each lifted residue $s$, for every $k$ the lift of $E$ contains a translate of $(0,k)$ by an integer congruent to $-s$ modulo $M_k$.

Doubling is an ergodic automorphism of $\Sigma$. Almost every point of $E$ has a first backward iterate outside $E$. Partition the points with such an iterate into $E_0,E_1$ by the parity of its positive iteration number. If $q$ and $2q$ both belong to $E$ and have first backward exits, the exit number for $2q$ exceeds that for $q$ by one. Hence $E_C\cap2E_C$ is null for both labels. The partition still covers almost all of each indicated lifted interval for almost every lifted residue, by Fubini. This supplies the geometry of a stable colour choice on a thick set of pure phases, with any band locations assigned separately. It gives no rank or colour laws satisfying the progression tests. Those tests must supply further information about which colour stabilizes in order to use a doubled-phase return.

## Large unwrapped boxes do not remove moving directions by themselves

Even large pure boxes in both colours at almost every lifted residue can occupy small compact phase sets at distinct real scales. For a geometric example on the one-dimensional solenoid, at the $k$th disjoint real band of a fixed ratio strictly between one and two, assign purity at angles in an interval of length $k$ over the zero angular residue modulo a number $M_k>k^2$. Use ordinary colour weights one half elsewhere, leaving wide gaps between the bands, and alternate the pure colour. Integer translations of the selected residue cell cover all angular residues. Every lift accordingly has unbounded angular box widths, while the projected pure windows occupy a proportion at most $k/M_k$ of the moving factor in their own bands. This example is only a geometry of weights. The enlargement argument needs further rank constraints to synchronize phases or real scales before it can contradict minimality of the moving dimension.

## Small anchors of unknown rank

`proofs/minimal-drift-and-small-anchors.md` supplies both colours at every projected phase of a least-dimensional factor. This does not replace the fixed-anchor comparison. In a pure angular chart with a common kernel rank $R(s)$, a small anchor in the same chart may have exactly $R(s_a)$. For such an anchor the two comparison signs within the chart already obey the phase progression rule. They need not force a colour flip. The secondary-scale three-window argument instead needs strict rank bounds from different macroscopic rank components. Bounds in only one of the colours still allow every progression across the three secondary windows to use the unconstrained colour.

## Sparse exceptions can prevent every fixed-offset descent

The fixed-offset conclusion of `proofs/density-zero-increasing-reflections.md` alone is consistent with a permutation of a whole tail of the positive integers, even when all the candidate pairs have one colour. There is an order of type $\omega$ on $\mathbb N$ in which, for each fixed integer $a$, the set of $n$ with $n\prec 2n-a$ has upper Banach density zero. This order does have monotone progressions. The construction isolates the additional work needed from progression avoidance in an infinite-descent argument.

Use the integer layers $I_k=[2^k,2^{k+1})\cap\mathbb N$, for $k\ge0$. Choose $b_1=1$ and $b_{j+1}=b_j+2^{b_j}+2$. Define a finite set $F_j$ to contain all layers through $I_{b_j}$. In each subsequent layer, take the union of the child intervals $[2l,2r+1]\cap\mathbb Z$ of the retained components $[l,r]\cap\mathbb Z$ in the previous layer, deleting the central two integers from each child interval. Begin with the one component $I_{b_j}$. At depth $d$ after that layer, every retained component has length $2^{b_j}-d$ up to the depth $2^{b_j}$ where the layer becomes empty. Retain nothing in later layers. This makes the $F_j$ nested and exhaustive. List the finite stages $F_1,F_2\setminus F_1,F_3\setminus F_2,\ldots$ in that order, and use decreasing numerical order within each stage.

For fixed $a$, take $n$ sufficiently large that $2n-a>n$. If $n$ is first listed in $F_j$, an increase $n\prec 2n-a$ requires $2n-a\notin F_j$. Outside a bounded neighbourhood of each power of two, for $n\in I_k$ the target is in $I_{k+1}$. When $k<b_j$, every such target lies in $F_j$. The active layer ranges $b_j\le k<b_j+2^{b_j}$ of the different prefixes are disjoint. In an active layer an increasing pair can begin only within a distance bounded in terms of $a$ from a retained component's ends or centre, where the two missing child values were cut out. This gives a bounded number of possible exceptions per component, independently of its length.

The components at each active depth occur in binary order. The gap between components numbered $i$ and $i+1$ starting at $i=1$ has length $2^{1+\nu_2(i)}$, where $\nu_2$ is the valuation at two. Each split creates a gap of length two and older gaps double. Any $r$ consecutive gaps therefore have total length at least
\[
\sum_{h=0}^{\lfloor \log_2 r\rfloor-1} 2^h\lfloor r/2^h\rfloor\ 
\ge \tfrac12 r\lfloor\log_2 r\rfloor.
\]
Here each gap contributes at least $\sum_{0\le h\le\nu_2(i)}2^h$ and every block of $r$ consecutive indices contains at least $\lfloor r/2^h\rfloor$ multiples of $2^h$. A segment of length $L$ in a single layer thus meets $o(L)$ components, uniformly in the layer and the depth. Indeed, all the gaps between the met components lie inside the segment. The bounded exceptional count per component gives the same estimate for exceptional positions. An interval of length $L$ meets $O(1+\log(L+1))$ layers, since the layer endpoints are powers of two. To sum the uniform bounds, fix $\varepsilon>0$ and use the bound $\varepsilon$ times the segment length whenever that length is above a fixed threshold. The short segments, and the bounded contributions near the layer endpoints, give $O_{a,\varepsilon}(1+\log(L+1))$ more exceptions. This proves upper Banach density zero.

The two central deletions in the first partially retained layer give four consecutive integers with the two endpoints in $F_j$ and both inner points outside it. Such a pattern cannot occur within one colour at a prefix cut in an AP-free order. In an arithmetic progression of length four, if both outer points precede both inner points, the two constituent progressions force opposite orders of the inner pair. The same argument applies when both inner points precede both outer points. A new route is to use these forbidden four-point patterns at actual prefix cuts to control the propagation of the sparse exceptions.

## Complementing the old anchor residues at each stage

A proposed extension rule for the two finite prefixes was to choose a new power-of-two modulus, give each residue occupied by an old anchor the opposite colour, and order new values by a binary ordering of the residues. Complementing the anchor residues breaks the reflection recurrence when the new midpoint and its reflection have equal residues. The obstruction in `proofs/complemented-residue-templates.md` already applies to comparisons between opposite parities. The complement assignments turn any one-anchor precedence condition at the preferred parity into a reflection symmetry of the original colouring at that midpoint. If the two parity preferences agree, the opposite parity eventually has period four. If they differ, alternating the two reflections extends an arithmetic progression indefinitely, with one infinite parity subsequence in each colour. The proof leaves open rules that keep some anchor residues in the same colour or choose the order of opposite parities differently at different magnitudes.

The completion approach fails with arbitrary assignments of colours on the whole tail if a single binary-digit order in each colour must handle all one-anchor comparisons. See `proofs/binary-tail-completions.md`. In the opposite-preference case two successive reflections return to the original residue modulo four with the original colour. The two resulting affine maps can collide across a fixed translation and force eventual periodicity in that residue. This also blocks a direct analogue of the safe binary completions used by Boon Suan Ho for the four-term problem in arXiv:2609.12780. It leaves open strategies that give up a common binary comparison for the whole remaining tail.

## Finite extensions and their scope

The finite compatibility test controls every progression with at least two listed terms. It leaves further constraints on the future order. For example, take prefixes $(1,4)$ and $(18,10,57,30)$. Both are AP-free. The first requires 7 in the second colour. The second requires 2 and 3 in the first colour, from the pairs $(18,10)$ and $(57,30)$. Its positive reflections from earlier endpoints are $2,96,104,42,50,3$, none equal to 7. These requirements are compatible. Any eventual order of the first colour puts 1 and 4 before both 2 and 3. The progressions $(1,2,3)$ and $(2,3,4)$ force opposite orders of 2 and 3, so this state cannot extend to a solution.

The residue cutoffs in `proofs/prescribing-initial-colours.md` therefore support the finite coverage condition for arbitrary prescribed colours. They do not control the earlier order of the listed values across stages. A disproof cannot rely solely on finding a finite initial colouring that rules out all compatible finite covers.

Individual reachability of specified forced entries can be strictly weaker than simultaneous reachability. Start the first list with $(11,10)$. For the second list append the pairs $(2Y-t,Y)$ for $(Y,t)=(100,1),(1000,4),(10000,6),(100000,7),(1000000,8)$ in that order. The only positive reflections at most 23 from earlier endpoints in the second list are the targets $1,4,6,7,8$. Reflections between pairs exceed the earlier pair and can equal a member of the newer pair only if the earlier endpoint was that pair's target $t$. No earlier endpoint is that small. The large spacing keeps these reflections below the following pair. The second list is AP-free, and its requirements are compatible with the first list's requirement at 9. The first list can be extended by $(1,6,8)$ or $(4,7)$ with the second fixed. Both claims follow from the reflection test since the only possible conflicts are at those five targets. But the progressions $(1,6,11)$, $(4,7,10)$, and $(6,8,10)$ require $1\prec6$, $4\prec7$, and $6\prec8$. The progression $(4,6,8)$ requires $6\prec4$. Therefore $1\prec6\prec4\prec7$, which makes $(1,4,7)$ monotone. This excludes a joint extension listing all five, including extensions of both lists.

The condition that each prefix extends to an AP-free order on its currently forced values is also insufficient. Take the first prefix $(19,22,1977,1000)$ and the second $(17,26,199979,100000)$. Their requirement sets, obtained by testing all six positive reflections per prefix, are $\{23,25,1978,1981,3932,3935\}$ and $\{21,35,199974,199983,399932,399941\}$, respectively. The sets are disjoint. In either list appending the other list's entire requirement set in decreasing numerical order gives an AP-free list. This can be checked by taking each ordered pair $(x,y)$ and testing whether $2y-x$ occurs later than $y$. The integer 20 has no assigned colour. In the first list the progressions $(19,20,21)$ and $(20,21,22)$ give opposite comparisons of 20 and the required 21. In the second list the progressions $(17,20,23)$ and $(20,23,26)$ give opposite comparisons of 20 and the required 23. Therefore no compatible extension reaches 20, even if both lists are allowed to advance.

Compile the bounded beam search with `c++ -std=c++17 -O3 prefix_search.cpp -o tmp/prefix_search` and run `tmp/prefix_search 1800 18 96 1 42`. The five arguments are beam width, numerical lookahead from the least missing value, maximum number of placements, scoring rule, and tie-breaking seed. The program prunes any state with two unlisted forced points of one colour that must each precede the other, using earlier anchors. The search covered $[1,23]$ with the lists below. This search also tests heuristic choices and does not certify any bounds on reachability.

```text
0: 10 6 8 7 9 29 30 16 20 18 19 14 15 17 13
1: 5 1 3 2 4 23 21 22 12 11
```

## Stripes of increasing width

The proposed colouring used the parity of $j+\lfloor n/2^j\rfloor$ on $[4^j,4^{j+1})$. Its monochromatic runs in any fixed affine slice have lengths sublinear in their values. To see this, for all large $j$ each individual stripe of width $2^j$ contains a point of the slice. A run in the slice therefore remains in one stripe or joins the adjoining stripes at a slab boundary. Even at that boundary the total width is at most $3\cdot2^j$ on the original scale.

The colouring also precludes an infinite strictly increasing chain $u_{i+1}=2u_i-f_i$ in one colour for any fixed finite set of positive anchors. Write $H=\max f_i$ and $\lambda=\lim u_i/2^i$. The limit exists since the normalized values decrease and are bounded below. It is positive because some $u_i>H$ and the sum of all remaining normalized subtractions is at most $H/2^i$. The identity $u_i=2^i\lambda+\epsilon_i$ holds with $1\le\epsilon_i\le H$. Thus for all large $i$, $\lfloor\log_2u_i\rfloor=i+\lfloor\log_2\lambda\rfloor$, including when $\lambda$ is a power of two. The slab index $j$ increases by one on alternate edges. When it increases, write $u_i=Bq+r$ with $B=2^j$ and $0\le r<B$. The quotient at the next term, with divisor $2B$, is $q-1$ if $2r<f_i$ and $q$ otherwise, for $B>H$. Staying in one colour requires the former case because $j$ increases. The new remainder is in $[2B-H,2B-1]$. On the next edge the divisor stays $2B$. For large $B$, doubling and subtracting an anchor leaves a remainder in $[2B-3H,2B-3]$. At the following slab change this remainder is greater than $H/2$, so no anchor can decrease the quotient. That edge changes colour, a contradiction.

The construction fails because the whole array of odd-quotient stripes has progression constraints along horizontal and slanted lines as well as within individual stripes. The proof in `proofs/slanted-grid-comparison.md` uses two separated batches of fixed anchors. The two reflections land on successive horizontal indices and force the vertical early parities to alternate. A slanted line of late vertical parity then supplies the reverse comparison. The argument currently requires the stripes and reference lines to contain every relevant point.

## Grouping log-periodic runs into binary stages

I tried ordering stages made of several whole runs of one colour, using a binary-digit order inside each stage. If a real progression can use intervals interior to two runs of the stage and one run outside it, the other run must join the stage for this rule to work at large scales. The outside progression term could be the midpoint, in which case there is no such restriction. When the outside term is an endpoint, the open choice of the progression parameters allows either parity comparison of the two inside terms. One comparison gives a monotone progression no matter which of the two stages is earlier.

The exploratory code `tmp/stage_search.py` closes components under endpoint reflections, with midpoint formation available as an extra condition under `--include-midpoints`. For two-colour templates with growth factor $R$ the run intervals in turn $t$ are obtained by multiplying fixed intervals partitioning $[1,R)$ by $R^t$. Equality requirements are propagated using the reflection ranges $2I-J$ and $2J-I$ of two intervals $I,J$ in the same component. Inclusion of two different turns of the same run type forces infinite merging by repetition. The command `python -B tmp/stage_search.py 8500` found an infinite merge under the weaker reflection-only rule in every sampled configuration, 8500 at each of 8, 10, 12, 16, 20 and 32 runs. These counts used floating-point interval tests. The extra midpoint constraint gave infinite merging in 2800 cases per run count. The reflection-only search did not produce a candidate with eventually finite stages.

`tmp/bridge_search.py` adds comparisons across gaps using the separate criterion of `proofs/cycles-with-run-bridges.md`. The command `python -B tmp/bridge_search.py 1400` found a cycle in all 1400 sampled templates for each of 8, 10, 12, 16, 20 and 32 runs. This sampling uses floating-point intervals. A targeted check selected samples with an acyclic strict doubled-run graph. At the six run counts 8, 10, 12, 16, 24, 32, among 30000 samples each with seed 859197, the counts passing the strict graph were respectively 35, 116, 257, 492, 1064, and 1440. All failed the augmented graph. Two apparent survivors from a separate search near exact boundary contacts with growth factor 4 had interior overlaps of smaller width than the tolerance. Exact rational arithmetic gave cycles for both. A proof of universal cycle existence would still be needed to rule out arbitrary finite log-periodic templates.

The universal pairwise bridge conjecture is false. The linear arithmetic search in `tmp/bridge_smt.py` produced an exact acyclic template with 16 runs at growth factor $6/5$. The rational endpoints are the first model in `tmp/bridge-smt-full-6-5.txt`. Substituting them and the listed ranks verifies equality for every pairwise bridge and strict decrease for every reflection edge including endpoint contact. Bridges beyond the second turn cannot occur, since all run widths are less than one fifth of their left endpoints and a target lower endpoint at least $(6/5)^3$ exceeds the source upper endpoint by at least one fifth of the target lower endpoint. The cases of adjacent bridges alone admit counterexamples at 14 runs for $341/200$ and 16 runs for $6/5$. The pairwise counterexample does not evade the stronger reflection closure. A computation with the exact endpoints and `tmp/stage_search.py` finds that closure merges different turns of the same run type. `proofs/comparisons-through-two-runs.md` proves the comparison rule underlying this strengthening.

## Further prefix search

Policy 3 in `prefix_search.cpp` propagates transitivity and the midpoint implications in each set of unlisted values forced to have one colour. It starts with the anchored comparisons due to that colour's prefix. Any strict cycle is a valid reason to prune the state. The check does not branch on undecided comparisons. With width 8000, lookahead 18, limit 90 and seed 42 it found compatible prefixes covering $[1,19]$ after 22 placements. Width 24000 with lookahead 27 and seed 220 covered only $[1,14]$. Both are below the previous coverage of 23. The beam favours prefixes with few pending requirements, which can remove states that need long extensions before covering the next integer.

## Bounded-lag orders

The normalization in `proofs/bounded-lag-normalization.md` leads to `tmp/lag_sat.py`. Each variable for an integer specifies its colour. A comparison variable for a pair specifies its order, unless lag already requires the smaller integer to be first. Each AP gives two clauses excluding the two monotone orientations conditional on colour agreement. The solver adds transitivity clauses when the proposed order of either colour has a directed triangle, and directly checks all pairs and their reflections before returning finite lists.

Using PySAT 1.9.dev25 in `tmp/satlib`, `PYTHONPATH=tmp/satlib python -B tmp/lag_sat.py 80 3 --rounds 350 --conflicts 130000` found orders of $[1,80]$ with lag 3. The command with arguments `100 4 --rounds 600` found orders of $[1,100]$ with lag 4. Seeds were the solver defaults. Further tests found lag 3 through 120 and lag 6 through 150, with the lists in `tmp/lag-120-3.txt` and `tmp/lag-150-6.txt`. At lag 4 and horizon 150, the conflict limit with arguments `--rounds 400 --conflicts 160000 --cycles 18000` interrupted the search at round 27. A longer run reached round 50 before the time limit. These results give finite templates and no rule for extending them through every scale. The finite models place many points from the same parity and numeric band together, with different bands in the two colours. A usable construction needs stage choices that reproduce across scales without keeping the lowest digit preferences fixed throughout either tail.

The subsequent lag-2 run through 80 produced checked lists in `tmp/lag-80-2.txt`. The searches reported infeasibility through 90 at lag 2 and through 150 at lag $5/2$, with logs `tmp/lag-90-2.txt` and `tmp/lag-150-five-halves.txt`. These solver results lack independently checked unsatisfiability certificates. The sampled search in `tmp/digit_stage_search.py` also rejected the tested template with a type consisting of binary length phase, popcount modulo three, and two digits after the leading one, with offsets through three. A modulus or a fixed digit statistic gave no extension rule.

## Independent binary stages

`tmp/independent_stage_sat.py` assigns each $n$ a colour and a stage in $[k,k+d]$, where $k=\lfloor\log_2 n\rfloor$. Within a stage, the order reads bits from least to most significant, with preferences allowed to depend on the lower bits, stage and colour through a fixed digit depth. At greater depths, zero is preferred. The encoding uses Boolean stage thresholds and verifies a returned order by testing the reflection of each earlier endpoint through each later midpoint, independently of the comparison variables. Models on all finite truncations for fixed $d$ and depth would give a solution by compactness, since each stage is finite. Restricting any infinite solution in this template to the multiples of two to the preference depth would give the same offset bound with zero-first comparisons at every digit in the rescaled coordinates.

With `PYTHONPATH=tmp/satlib python -B tmp/independent_stage_sat.py`, run positional arguments `1000 3` or `1200 4` with `--depth 0 --conflicts 2500000` to reproduce the two largest checked examples so far. The results are stored in `tmp/independent-stages-1000-3-0.txt` and `tmp/independent-stages-1200-4-0.txt`. The test with `400 2 --depth 0 --conflicts 1500000` reported infeasibility without a checked certificate. The large feasible examples exploit broad initial bands before both colours have many anchors in both parities. No recurrent pattern of stage transitions has emerged.

## Two-colour annuli with prescribed early anchors

`tmp/annulus_sat.py` tests whether both AP-free orders on an interval can simultaneously place fixed anchors first. It imposes the reflections from each anchor and tests transitivity by adding clauses for directed triangles. The word assigns one colour per anchor in $[1,H]$. The instance `20 80 00001111` found a checked order. The instances `40 240 00001111` and `64 512 0000000011111111` reached their conflict limits, as did the interleaved words in `tmp/annulus-18-150-00101101.txt` and `tmp/annulus-30-210-anchors16.txt`.

For the single-transition anchor words, the obstruction cannot hold at any sufficiently distant annulus. Choose a real cut $s$ between the two groups and an integer $M$ more than twice the entire anchor span. Colour the tail by the half of $[0,M)$ containing $(n-s)\bmod M$, using the upper half for anchors below $s$ and the lower half for anchors above it. If necessary increase $M$ so that all anchors have these phases. Every same-colour AP lifts to a progression of the quotients $\lfloor(n-s)/M\rfloor$, since the three remainders lie in a half-open interval of length $M/2$ and their midpoint defect is a multiple of $M$. Add 1 to the quotient on the upper-half colour so that both colours' anchors have quotient zero. All sufficiently distant values have positive images. The zero-first binary order of the images puts the anchors first, with the original integer binary order as a tie breaker on positive images. At zero the anchors admit any prescribed AP-free order. This construction works on every finite window in the distant tail and explains why those conflict limits cannot become negative certificates. Its colour classes on the tail contain complete arithmetic progressions.

The `--periodic` option seeks a periodic tail with orders on residues modulo the period. It uses the reflected residue as the third term in a progression and requires every nonconstant anchor comparison. For the anchor word `00101101`, periods 16, 24, 32, 48, 64 and 96 were reported infeasible, and periods 128, 192 and 256 reached the conflict limit in the tests with arguments `--rounds 180 --conflicts 60000` or the initial period-32 test with `--rounds 150 --conflicts 80000`. The logs give solver evidence only. A finite cyclic model would require its ranked residue comparisons to work across every wrap of the modulus. An ordinary annulus allows nonperiodic colours and comparisons, so the modular tests have a narrower scope.

The follow-up on November 29 found valid orders for `[24,104]` with both `00010111` and `001011010011`. The command `PYTHONPATH=tmp/satlib python -B tmp/annulus_sat.py 24 104 WORD --rounds 220 --conflicts 80000 --cycles 20000` reproduces the tests with `WORD` replaced by each anchor word. The model checker reflects every earlier endpoint through each later midpoint in its colour, including the prescribed anchors as earlier endpoints. The word `00010111` also gives a checked order on `[40,160]` with `--rounds 240 --conflicts 100000 --cycles 20000`. The word `001011010011` reaches its conflict limit on `[36,150]` with `--rounds 220 --conflicts 100000 --cycles 20000`. These outcomes leave unbounded annuli with interleaved anchors undecided. The logs are `tmp/annulus-24-104-transition8-round2.txt`, `tmp/annulus-24-104-interleaved12-round2.txt`, `tmp/annulus-40-160-transition8-round2.txt` and `tmp/annulus-36-150-interleaved12-round2.txt`.

The test `tmp/rank_exception_search.py` adds binary comparisons at depth two for pairs outside a prescribed number of exceptions. It checks the returned order by reflection of prior entries, checks the binary comparisons among nonexceptional entries, and counts both colours in each required residue and band. Run it with `PYTHONPATH=tmp/satlib python -B tmp/rank_exception_search.py 40 200 00101101 12 --bands 4 --minimum-balance 4 --reverse --rounds 240 --conflicts 100000`. The solver found a checked model at round 115 with 12 exceptions and opposite binary preferences in the two colours. Dropping `--reverse` hit the conflict limit at round 128. The respective logs are `tmp/exceptions-40-200-12-balanced-reverse.txt` and `tmp/exceptions-40-200-12-balanced.txt`. Allowing a sparse exceptional set therefore remains relevant even with several bands containing both colours in every tested residue.

## Fixed anchors in a three-term progression limit

Atomlessness of the rank law on a whole real layer does not imply atomlessness after conditioning on its coset over $G/H$. The Fubini argument against conditional atoms along the real coordinate needs an atomless real distribution of the selected atom at a fixed phase. An atom value depending only on the quotient coordinate would evade that argument. There is also a local example compatible with the progression comparison alone. On a short arc chart of the $2$-adic solenoid $(\mathbb R\times\mathbb Z_2)/\mathbb Z$, take a rank depending only on the $2$-adic coordinate in the chart, ordered by its binary digits from least to most significant. Choose the arc short enough that every progression entirely in the chart uses no wrap in the real coordinate. The rank is then atomless over the chart and obeys the phase progression constraint there. This construction can give ranks constant on an independent $H$-factor and still diffuse across quotient phase. It gives no model of all the anchored constraints. The moving-coset comparison needs additional control of such atoms or a way to test other quotient phases with small anchors.

In fact a solenoid can also satisfy the current fixed-anchor constraints on the whole phase group. Take $G=H\times Q$, with $H$ a procyclic residue group containing the full $2$-adic residue factor, and $Q=(\mathbb R\times\mathbb Z_2)/\{(k,-k):k\in\mathbb Z\}$. Use the unit shift in $H$ and zero in $Q$. Write a quotient phase as $(t,z)$ in its unique representative with $0\le t<1$. Assign colour 0 to $0\le t<1/2$ and colour 1 to $1/2\le t<1$, independently of the real coordinate. On each colour use rank $b_C(z)/2$, where $b_0$ reads binary digits least significant first and $b_1=1-b_0$. The Haar law in the chart has uniform $t$ and uniform, independent $z$. Thus each colour's rank measure has density one on $[0,1/2]$. For a phase progression with all three terms in the same half, the angular coordinates have $2t_2-t_1-t_3=0$, since this is an integer strictly between $-1$ and $1$. The three $z$ coordinates then form a $2$-adic progression, for which the first differing bit places the midpoint outside the endpoints in the binary rank. The ranks are constant in the real coordinate on each phase. A fixed shift changes only $H$. An anchored double takes $(t,z)$ to $(2t-k,2z+k)$ for $k=\lfloor 2t\rfloor$. If both entries have the same colour, then $k=C$ and $b_C(2z+C)=b_C(z)/2$. This checks all same-colour fixed-anchor comparisons. The deterministic labels on these affine phase maps give consistent joint laws. This model has a conditional rank atom in each occupied coset. The frequencies $2^{-m_j}$ and their successive halves with $m_j\to\infty$ and $j-m_j\to\infty$ give the character group $\mathbb Z[1/2]$ of this quotient in the scaling construction.

Integer windows with period $P_j=2^{m_j}$ illustrate the missing constraints. Colour the first half of each period by 0 and the second by 1, and compare within a colour by binary order of the period index with preferred bit $C$ at every level. Break ties within one period by binary order of its integer entries. In a same-colour progression the fractional coordinates are in one half-period, so the period indices form a progression. Binary comparison at the first differing bit handles distinct period indices. When the indices agree the tie-breaking order handles the progression. A fixed anchor $a>0$ can violate the model order in colour 1 near the start of the second half of a period. If a source is $P_j k+r$ with $P_j/2\le r<(P_j+a)/2$, then its reflection has index $2k$ and still has colour 1 for large $P_j$. It lies on the wrong side of the source in its binary order. This region is of bounded width per period. The limiting inequalities miss every such violation when $P_j\to\infty$. A possible next step is to compare the two actual colours across these boundaries using good reference progressions in several neighbouring periods. A proof has to handle preferences that vary below the first bit, since the two colours can choose their next preferences to make an opposite carry decrease in rank on one of the two source parities.

The finite cut test `tmp/solenoid_cut_search.py` fixes a repeated-bit preference tree on the period indices and a specified local binary tree within each period. It leaves colours free in bands about the two angle boundaries. The command `PYTHONPATH=tmp/satlib python -B tmp/solenoid_cut_search.py 48 1 10 00101101 --seed opposite --repeat --explain` prints a unit-propagation contradiction using only the checked progression and anchor clauses. At the same period and span the word `11110000` gives a feasible order checked by reflection of all earlier entries. Wider free bands at period 128, starting period 17 with 24 periods and width 30, were reported infeasible for `00101101` with the `index` seed. Those computations fix the inner rank preferences and do not constrain errors outside the free bands. The moving-anchor proof in `proofs/solenoid-boundary-comparisons.md` replaces these computational tests in the asymptotic solenoid model. It obtains the two conflicting rank comparisons wholly inside the colour-1 cores.

The Fourier error used for the rank limit controls averages over two free progression coordinates. It does not control the single-coordinate average obtained by fixing an anchor. For an example at scale $N$, assign a fair independent bit to each integer $y$ in $[N,5N/4]$. Assign a second label at $2y-1$ using a copy of the bit, or its complement. On their respective domains both label functions have the same weak limit and uniformly vanishing nonconstant Fourier error relative to half the domain indicator. For each cyclic frequency, the centered Fourier sum on either domain is a sum of independent bounded terms. The exponential bound for such sums and a union bound over the $O(N)$ frequencies give a realization with supremum error tending to zero. Nevertheless the average of the product at $y,2y-1$ tends to one half for a copy and is zero for a complement, when normalized by the first domain's size. Both limits use the same real and residue information, and the trilinear approximation remains valid. A fixed-anchor transfer needs joint labels or an argument forcing the anchored comparison directly from the marginals.

Properness alone also cannot give a finite extent for the rank levels in the limit. Let $b(n)$ be the binary fraction whose bits are the digits of $n$ in order from least to most significant. List the integers by increasing $n^{1+b(n)}$, breaking ties in numerical order. This is an enumeration of type $\omega$ because the key is at least $n$. On every compact range of $n/N$ the effective exponent $\log(n^{1+b(n)})/\log N-1$ differs uniformly from $b(n)$ by a quantity tending to zero. For the exponential weights in the rank limit, the distribution of these exponents tends to uniform measure on $[0,1]$. The first finitely many bits of $b(n)$ are uniform asymptotically by counting residues in each compact band, and the bands outside a compact range carry arbitrarily little weight. Thus the cumulative distribution of the effective exponent converges uniformly to the uniform cumulative distribution. The greatest point weight is at most $1/N$, so the weighted rank differs from $b(n)$ by a quantity tending uniformly to zero on each compact range. Every fixed phase has constant real rank in the resulting limit. For each $y>1$ divisible by four, the anchored progression $(1,y,2y-1)$ is monotone in the actual order. The first entry has key 1, and $2y-1>y$ has a larger effective power of its base because $b(2y-1)>b(y)$. The offending anchor exits every compact positive real window when the scale grows.

The abstract marginal and joint rank constraints also allow full colour support. Use $G=\mathbb Z_2$, $\delta=1$, $p_0=p_1=1/2$, and $r_0(x,\xi)=r_1(x,\xi)=b(\xi)/2$, where $b$ reads the digits from least significant to most significant as a binary fraction. The rank mass in each colour is Lebesgue measure on $[0,1/2]$. Binary comparisons exclude strict monotonicity at independent phases. For the joint labels take one fair bit $s$ and give every point of real coordinate $y$ the colour $s+\lfloor\log_2 y\rfloor$ modulo two. Fixed shifts in phase leave this colour unchanged, and every anchored doubling flips it. The ranks are evaluated at the prescribed phases. These joint laws are consistent for finite combinations of the shift and doubling maps and meet all fixed-anchor comparisons. This is an abstract model for the limiting constraints. To exclude it using the integer orders requires information about events whose relative measure can vanish, especially where colour changes under a fixed translation.

## Other forms of the record argument

An angular reflection-closure search in `tmp/angular_stage_search.py` collapsed all equal-rank grid cells forced by reflections of two cells in the same rank set. The loop over `python -B tmp/angular_stage_search.py SIZE` for sizes 4 through 12 found a cycle on periodic rank components for every nonuniform-run word beginning in 0. The stronger guess that a bounded rank component could contain only one run fails on `00001011`: cells 4 and 6 through 7 of colour 1 are forced into one bounded component. The proof in `proofs/stationary-single-character-colours.md` uses only intervals of maximal length and works for measurable periodic profiles without a grid assumption.

An inverse record of a colour at value $v$ has enumeration position above that of every smaller value of its colour. There are arbitrarily large inverse records, by unboundedness of the position function. Fix an anchor $f$ of that colour before taking a sufficiently large inverse record $v$ of matching parity. The value $(v+f)/2$ lies between $f$ and $v$, so if it has the same colour it precedes $v$. It also follows $f$ once it exceeds the numerical maximum of the finite prefix through $f$. This would give a monotone progression. Thus inverse records transfer same-parity anchor patterns into the opposite colour at half their spacing. The parity of inverse records can be restricted, so the transfer does not compress an arbitrary chosen pattern. Alignment of two opposite-colour inverse records within a fixed distance, or of one at roughly four times a forward record, would collide with the transfer from the other record. No condition found so far forces such alignments.

## The proposed construction

For an irrational period and a fixed finite anchor set \(F\), strictly increasing chains \(u_{k+1}=2u_k-f_k\) with \(f_k\in F\) that stay in one half-interval class have a length bound uniform in the phase and starting point. The unrestricted recurrence admits the constant chain \(u_k=f\) with \(f_k=f\) for any anchor \(f\) in that class. The order inside a full interval propagates a forced comparison between different parts of two runs. Maximal positions in the early mod-4 classes then decrease along successive overlapping doubled runs, ruling out the proposed construction.

The run-ratio claim in the packet needs an eventual qualifier. Each sufficiently far complete run has ratio less than \(3/2\) when \(p<2\log_2(3/2)\). Early nominal gaps may contain no integers and allow runs to merge. For example, take \(p=1/\sqrt{2}\) and \(\theta=\sqrt{2}\log_2 3\). Then \(2,3\in A_\theta\), since \(1/2<\sqrt{2}\log_2(3/2)<1\), which follows from \(1/2<\log_2(3/2)<2/3\). This gives an initial integer interval of ratio \(3/2\). Neither this exception nor the asymptotic ratio bound affects the interval descent.

## Limits of the obstruction

The overlap graph can be acyclic in both colours for eight arcs. The exact example in `proofs/eight-run-example.md` still fails by a comparison generated with five multipliers. The graph alone gives no conclusion for acyclic examples. Keeping each run contiguous in the order is also insufficient. Any successful finite log-periodic colouring must interleave infinitely many runs of at least one colour.

Applying Geneson's stage separation to both colours with staggered cuts would require that no monochromatic progression meet two stages. This is impossible even for arbitrary finite stage sets. In every two-colouring with both colours infinite, some anchor belongs to infinitely many monochromatic progressions. No finite stage containing it can contain all those progressions. See `proofs/anchored-progressions-in-two-colours.md`.

A constant number of far values with a fixed finite anchor set cannot witness an infeasible window. This follows from `proofs/anchored-window-size.md`, independently of how the far values are split into thin bands or how widely separated the bands are. General fragmented sets would require growing finite witnesses or a different infinite descent. The comparison proved for missing values requires spaced omissions or spaced clusters after further deletions. Arbitrary positive-density fragmentation need not satisfy these conditions.

Unconstrained finite-order feasibility cannot establish an enumeration of type \(\omega\), since the binary-digit order works on every finite set. The compactness criterion needs uniform finite deadlines for each value across all truncations. No such deadline function or general obstruction was obtained.

## Rechecking the computations

All retained conclusions have natural-language proofs. The only numerical checks in the eight-arc proof are comparisons of positive integers. The following reproduces them and the overlap table with Python 3.

```python
assert 2**223 < 3**141 < 2**226
assert 2**319 < 5**141 < 2**328
bounds = (0, 1, 2, 4, 6, 7, 8, 11, 14)
expected = [set(), {3}, {4, 6}, set(), {6}, {7}, {0}, {1, 3}]
for shift in (5, 19, 47):
    neighbours = []
    for source in range(8):
        targets = set()
        for target in range(source % 2, 8, 2):
            for turn in range(8):
                start = bounds[target] + 14 * turn
                stop = bounds[target + 1] + 14 * turn
                if bounds[source] + shift <= stop and start < bounds[source + 1] + shift:
                    targets.add(target)
        neighbours.append(targets)
    assert neighbours == expected
```

I used the following exploratory calculations to select arguments. The proofs use the exact conditions spelled out in their statements.

- Enumerated positive integer arc lengths with total period at most 15, for 2, 4, 6 and 8 arcs. For each composition lexicographically minimal under cyclic rotation, I checked shifts \(1,\dots,p-1\) in increasing order using the overlap inequalities and repeated deletion of sinks. The first acyclic eight-arc example had lengths \((1,1,2,2,1,1,3,3)\), period 14 and shift 5. I also applied the inequalities with exact rational lengths to the eight-arc example in the Lopez et al. addendum and found an acyclic graph.
- Enumerated cyclic interleavings of the shifted and unshifted endpoints for 2, 4, 6 and 8 arcs, allowing any two cyclically ordered lists of endpoints. Starting with unshifted endpoint 0, choose the positions of the remaining unshifted endpoints and the index of the first shifted endpoint. On each open segment read the most recent labels of both types and add an edge if their parities agree. Sink deletion gave 0, 0, 24 and 640 acyclic interleavings respectively. For six arcs, rotation, reversal and interchanging lists reduced the 24 to three forms. The equal-length argument in the proof supersedes this enumeration.
- For lengths \((1,1,2,2,1,1,3,3)\), tested the multipliers \(1,\dots,32\) for shifts \(5+14t\), \(0\le t\le20\), using floating-point logarithms only for discovery. Sort the breakpoints \((b_i-D\log_2 m)\bmod14\) for a shift \(D\), evaluate each intervening midpoint and keep the longest initial ladder in one colour. Start with 0 ordered before the ladder and use alternating comparisons to construct edges with period displacements. The same ladder test was applied to the rational Lopez arc lengths with shift 1. Strict and endpoint behavior requires separate exact checking.
- For shifts 19, 47 and 103, used the supplied `code/apsolver.py` propagation routine on multiplier sets up to 16, 48 and 96 at those floating-point phase midpoints. Use each monochromatic set of multipliers together with 0 and initialize all comparisons \(0\prec m\). I stopped the increasing horizons for shift 47 after finding the comparison \(6\prec5\) within successive copies of arc 7 at horizon 16. Testing subsets at the discovery phase gave \(\{0,2,3,4,5,6\}\). The five displayed implications in the proof certify that comparison. For shifts 19 and 103 this propagation search found no directed cycle with nonnegative total period displacement. This is only a report of the searched multipliers, phases and implications.
- Used the same finite order solver for the punctured interval \([-r,r]\setminus\{0\}\) with \(-2\prec-1\) and \(1\prec2\), for \(r=3,4,5,6,7\). It returned feasible through 6 and infeasible at 7. Also tested local opposite-parity pairs \(0,d\) with \(d=1,3,5\), intervals \([-r,d+r]\), \(r=8,10,12,16,20,24\), and one omitted point other than the pair. The premise fixed the order of the first available adjacent pair according to early evens and forced \(d\prec0\). Near-edge counterexamples showed that fixing a phase in a short boundary fragment is insufficient. The step-3 alignment proof and the intact-block argument give the conditions actually used for intervals with omissions.

## Reversal search for shifts 19 and 103

`multiplier_search.py` uses the supplied `code/apsolver.py` for full finite-order feasibility. It sorts exact rational phase breakpoints in the variable \(X=2^{\varphi}\), so the results below do not depend on floating-point logarithms. The arc of multiplier \(m\) changes when \(Xm^D\) crosses an arc boundary of the form \(2^{b_i+14h}\). For every open phase cell and each colour, the search takes the monochromatic multipliers in its horizon together with 0. Phase cells giving the same multiplier set share the feasibility tests.

For each odd source \(j\) and positive even target \(k\), put 0 first and try the reversal \(j\prec k\) of the proposed \(k\prec j\). The solver closes the comparisons under the progression rule and transitivity, then branches on either order of an undecided pair. A checked feasible order also settles any pending reversals it satisfies. The table counts distinct multiplier-set and pair tests. “Initially forced” means the contradiction to the proposed reversal is already present after propagating the anchor conditions. “After reversal” means propagation finds the contradiction once the reverse is added. “After branching” means the full finite search exhausts both orders of the relevant undecided pairs.

| Shift | Horizon | Phase cells | Multiplier sets | Feasible reversals | Initially forced | After reversal | After branching | Node limit reached |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 19 | 16 | 84 | 164 | 2,419 | 120 | 9 | 0 | 0 |
| 19 | 48 | 252 | 504 | 67,906 | 1,018 | 767 | 1,733 | 0 |
| 103 | 16 | 84 | 156 | 2,229 | 92 | 99 | 0 | 0 |
| 47 (control) | 16 | 84 | 166 | 2,416 | 167 | 16 | 11 | 0 |

The graph combines these forced comparisons with doubled-arc edges, retaining the largest period displacement for each pair of arc types. The search enumerates simple cycles. A closed walk of nonnegative total displacement would contain such a cycle, by decomposing it into simple cycles and summing their displacements. At horizon 16, shift 19 gave a cycle in the odd class, with no nonnegative cycle in the even class. Horizon 48 supplied an even self-loop. Shift 103 gave a self-loop in each colour at horizon 16. The searches for shifts 19 and 103 stopped once there were witnesses for both colours. The exact proofs are in `proofs/eight-run-shifts-19-103.md`.

The logs preserve the counts, the newly infeasible reversals and the retained graph edges. Each multiplier witness in an edge includes its zero-based phase cell index, source, target and multiplier set. The following reruns reproduce the logs with a limit of 10,000 branching nodes per reversal.

```sh
python3 -B multiplier_search.py 19 16 | cmp - multiplier-search-19-16.txt
python3 -B multiplier_search.py 19 48 | cmp - multiplier-search-19-48.txt
python3 -B multiplier_search.py 103 16 | cmp - multiplier-search-103-16.txt
python3 -B multiplier_search.py 47 16 | cmp - multiplier-search-47-16.txt
```

The following Python 3 check reads the four phase rows of the proof, verifies the exact bounds and displacements, and independently checks the finite cores by exploring prefix sets. A candidate numerical middle can be appended to a prefix precisely when each progression with that middle has both endpoints in the prefix or both outside it. At the step when each middle is appended, this condition is equivalent to avoiding a monotone progression with that middle. The check also finds feasible orders for all three asserted comparisons with 0 first.

```python
from ast import literal_eval
from functools import cache
from itertools import combinations
from pathlib import Path

bounds = (0, 1, 2, 4, 6, 7, 8, 11, 14)
expected = {
    (19, 3072): (9, 8, (1, 5), (7, 4)),
    (19, 7): (7, 20, (0, 4), (0, 6)),
    (103, 240): (3, 4, (2, 12), (2, 15)),
    (103, 3840): (3, 4, (5, 12), (5, 15)),
}

def feasible(multipliers, earlier, later):
    values = frozenset((0, *multipliers))
    endpoints = {value: [] for value in values}
    for left, middle, right in combinations(sorted(values), 3):
        if left + right == 2 * middle:
            endpoints[middle].append((left, right))

    @cache
    def extend(prefix):
        if prefix == values:
            return True
        for value in values - prefix:
            if value == later and earlier not in prefix:
                continue
            if all((left in prefix) == (right in prefix) for left, right in endpoints[value]):
                if extend(prefix | {value}):
                    return True
        return False

    return extend(frozenset({0}))

seen = set()
for line in Path('proofs/eight-run-shifts-19-103.md').read_text().splitlines():
    if not line.startswith(('| 19 |', '| 103 |')):
        continue
    shift, phase, values, exponents = line.strip('|').split('|')
    shift, phase = int(shift), int(phase)
    multipliers = literal_eval(f'[{values}]')
    exponent_pairs = literal_eval(f'[{exponents}]')
    source, target, source_location, target_location = expected[shift, phase]
    assert source % 2 == 1 and target % 2 == 0
    assert len(multipliers) == len(exponent_pairs)
    locations = {}
    for multiplier, (lower, upper) in zip(multipliers, exponent_pairs):
        assert 2**lower < phase * multiplier**shift < 2**upper
        turn, coordinate = divmod(lower, 14)
        arc = bounds.index(coordinate)
        assert upper == 14 * turn + bounds[arc + 1]
        assert arc % 2 == source_location[0] % 2
        locations[multiplier] = (arc, turn)
    assert locations[source] == source_location and locations[target] == target_location
    assert not feasible(multipliers, source, target)
    assert feasible(multipliers, target, source)
    seen.add((shift, phase))
assert seen == expected.keys()
assert bounds[7] + 19 == bounds[2] + 28
assert bounds[1] + 28 < bounds[8] + 19
```

## Reversing a comparison across two nearby holes

Both windows below have width \(500(B+1)\) for their unmerged hole length \(B\). The tested points meet the unmerged trim \(200(B+1)\). Both tests retain a singleton between the holes as the proposed early point. Merging removes that point and gives a hole whose width requirement exceeds the original window width.

| Window | Holes | Intact phase interval | Fixed comparisons | Tested reversal |
| --- | --- | --- | --- | --- |
| \([0,1000]\) | \(\{499\},\{501\}\) | \([476,498]\) | \(480\prec481,\ 480\prec482\) | \(503\prec500\) |
| \([0,1500]\) | \([747,748],\ [750,751]\) | \([725,746]\) | \(737\prec738,\ 737\prec739\) | \(752\prec749\) |

In the first case the phase comparisons fix the even parity and the class \(0\bmod4\). The intact odd-radius triple \((491,494,497)\) gives \(494\prec497\) by the parity comparison. The progressions \((494,497,500)\) and \((497,500,503)\) then give \(500\prec497\) and \(500\prec503\). This contradicts the reversal.

In the second case the phase comparisons fix the odd parity and the class \(1\bmod4\). The step-1 progressions \((737,738,739)\) and \((738,739,740)\) give \(739\prec738\) and \(739\prec740\). By the fixed comparison \(737\prec739\), we have \(737\prec740\). Along the step-3 ladder \((737,740,743,746,749,752)\), this forces \(743\prec740\), \(743\prec746\), \(749\prec746\), and \(749\prec752\), contradicting the reversal. This certificate uses eight points.

For the finite search, use the values between the lower end of the phase interval and the late point, with the two holes omitted. An order of a full window would restrict to that set. The phase conditions alone are feasible in both tests. With the reversal imposed, both supports are infeasible. For reproducibility, the following uses the supplied solver and deletes optional points in increasing numerical order whenever the reversal remains infeasible. Each retained support is deletion-minimal relative to the five specified phase and comparison points. The script checks every three-term progression of each feasible order returned while testing deletions.

```python
from itertools import combinations
from runpy import run_path

solver_type = run_path('/data/slurm/ziyang/projects/JSP/refs/197/code/apsolver.py')['Solver']

def feasible(values, comparisons):
    solver = solver_type(values, comparisons)
    if not solver.solve(limit=10_000):
        return False
    order = [solver.W[index] for index in solver.order]
    assert sorted(order) == list(values)
    position = {value: index for index, value in enumerate(order)}
    assert all(position[before] < position[after] for before, after in comparisons)
    for first, middle, last in combinations(values, 3):
        if first + last == 2 * middle:
            assert (position[middle] < position[first]) == (position[middle] < position[last])
    return True

cases = (
    (476, ((499, 499), (501, 501)), 480, 500, 503,
     (480, 481, 482, 486, 488, 490, 491, 492, 494, 495, 496, 497, 498, 500, 502, 503)),
    (725, ((747, 748), (750, 751)), 737, 749, 752,
     (737, 738, 739, 740, 743, 746, 749, 752)),
)
for start, holes, phase, early, late, expected_core in cases:
    values = tuple(point for point in range(start, late + 1)
                   if all(not lower <= point <= upper for lower, upper in holes))
    fixed = [(phase, phase + 1), (phase, phase + 2)]
    tested = fixed + [(late, early)]
    assert feasible(values, fixed)
    assert not feasible(values, tested)
    core = values
    prescribed = {phase, phase + 1, phase + 2, early, late}
    for point in values:
        if point not in prescribed:
            reduced = tuple(other for other in core if other != point)
            if not feasible(reduced, tested):
                core = reduced
    assert core == expected_core
    for point in set(core) - prescribed:
        assert feasible(tuple(other for other in core if other != point), tested)
```

The finite certificates led to the general comparison using an intact interval and the descent in `proofs/descent-across-two-hole-blocks.md`. The comparison depends on the existence of enough choices of \(b\) for which both \(3b-2q\) and \(3b-2z\) lie in that interval. The two-hole examples supply those choices. Arbitrary fragmented sets need a separate way to supply the comparisons.

## Two odd-step references and missing bridges

Take the multiples of 3 and the multiples of 5 in \([15,90]\) as the references. Their six common terms have step 15. Impose \(60\prec63\) and \(60\prec66\), fixing the early parity to be even and the early mod-4 class to be \(0\). The common comparisons align both phases by `proofs/two-progression-comparison.md`. For each tested \(q\equiv0\pmod{12}\) and \(z\equiv5\pmod{10}\) below, use the full union of these references and \(\{q,z\}\) and impose \(z\prec q\).

For \((q,z)=(96,95)\), the phases alone are feasible. The reverse comparison is impossible. The bridge \(b=90\) has \(3b-2q=78\) in the first progression and \(3b-2z=80\) in the second. The internal triples \((78,84,90)\) and \((80,85,90)\) give \(84\prec90\prec85\). The triples \((84,90,96)\) and \((85,90,95)\) then force \(96\prec90\prec95\).

For \((q,z)=(132,95)\) the same candidate \(b=90\) has both midpoints \(48,85\) present and the second reflection \(3b-2q=6\) is absent. The other common point of class \(2\pmod 4\), namely 30, has neither second reflection present. The saved order in the code satisfies the phases and has \(95\prec132\). The code checks it against all 220 progressions in the full 38-point set.

| \(q\) \(\backslash\) \(z\) | 95 | 105 | 115 | 125 | 135 | 145 |
| --- | --- | --- | --- | --- | --- | --- |
| 96 | B | B | B | B | I | F |
| 108 | B | B | B | B | I | F |
| 120 | B | B | B | B | I | F |
| 132 | F | I | F | F | F | F |
| 144 | F | I | F | F | F | F |

A reversal marked B is ruled out by the bridge, one marked I is ruled out by comparisons elsewhere in the full set, and one marked F is feasible. The verifier starts with the prescribed phase and the comparisons from odd-radius triples inside each reference and its early-parity subprogression. Those comparisons follow from `proofs/interval-order.md` and the alignment proved in `proofs/two-progression-comparison.md`. Transitivity and the midpoint rule for every progression then give a strict cycle in all 17 B and I cases. Closure from the prescribed comparisons alone gives a cycle in ten of these cases. For F the verifier checks all progressions in the reference solver's returned order. A timeout from the solver raises an exception.

```python
from itertools import combinations
from runpy import run_path

first_reference = set(range(15, 91, 3))
second_reference = set(range(15, 91, 5))
fixed_phase = [(60, 63), (60, 66)]
saved_order = (
    80, 84, 36, 24, 40, 60, 70, 72, 90, 48, 42, 18, 20, 30, 50, 65, 66, 85, 95,
    132, 78, 54, 21, 25, 69, 45, 33, 15, 55, 35, 81, 57, 63, 39, 27, 87, 75, 51,
)
solver_type = run_path('/data/slurm/ziyang/projects/JSP/refs/197/code/apsolver.py')['Solver']

def progressions(values):
    return [(left, middle, right) for left, middle, right in combinations(values, 3)
            if left + right == 2 * middle]

def check_order(values, triples, forced, order):
    assert sorted(order) == list(values)
    position = {point: index for index, point in enumerate(order)}
    assert all(position[before] < position[after] for before, after in forced)
    for left, middle, right in triples:
        assert (position[middle] < position[left]) == (position[middle] < position[right])

def forces_cycle(values, triples, forced):
    after = {point: set() for point in values}
    for before, later in forced:
        after[before].add(later)
    while True:
        previous_count = sum(map(len, after.values()))
        for before in values:
            for later in tuple(after[before]):
                after[before].update(after[later])
        for left, middle, right in triples:
            if left in after[middle] or right in after[middle]:
                after[middle].update((left, right))
            if middle in after[left] or middle in after[right]:
                after[left].add(middle)
                after[right].add(middle)
        if any(point in after[point] for point in values):
            return True
        if sum(map(len, after.values())) == previous_count:
            return False

phase_comparisons = set(fixed_phase)
for reference, step in ((first_reference, 3), (second_reference, 5)):
    for left, middle, right in progressions(sorted(reference)):
        radius = (middle - left) // step
        if radius % 2:
            modulus = 2
        elif radius % 4 == 2 and left % 2 == 0:
            modulus = 4
        else:
            continue
        for endpoint in (left, right):
            if middle % modulus == 0:
                phase_comparisons.add((middle, endpoint))
            else:
                phase_comparisons.add((endpoint, middle))

rows = []
direct_cycles = 0
for early in range(96, 145, 12):
    row = []
    for late in range(95, 146, 10):
        values = tuple(sorted(first_reference | second_reference | {early, late}))
        triples = progressions(values)
        forced = fixed_phase + [(late, early)]
        bridge = any(point % 4 == 2 and 3 * point - 2 * early in first_reference
                     and 3 * point - 2 * late in second_reference
                     for point in first_reference & second_reference)
        if (early, late) == (96, 95):
            phase_solver = solver_type(values, fixed_phase)
            assert phase_solver.solve(limit=10_000)
            check_order(values, triples, fixed_phase,
                        [phase_solver.W[index] for index in phase_solver.order])
        if (early, late) == (132, 95):
            assert len(triples) == 220
            check_order(values, triples, forced, saved_order)
        with_phase = sorted(phase_comparisons | {(late, early)})
        if forces_cycle(values, triples, with_phase):
            direct_cycles += forces_cycle(values, triples, forced)
            row.append('B' if bridge else 'I')
        else:
            assert not bridge
            solver = solver_type(values, forced)
            assert solver.solve(limit=10_000)
            check_order(values, triples, forced, [solver.W[index] for index in solver.order])
            row.append('F')
    rows.append(''.join(row))
assert rows == ['BBBBIF', 'BBBBIF', 'BBBBIF', 'FIFFFF', 'FIFFFF']
assert direct_cycles == 10
```

The descent in `proofs/descent-with-two-progressions.md` uses four successive source witnesses in a compatible residue and both reflections from opposite-parity anchors sharing the target residue. The colouring in `proofs/colouring-without-linked-comparison-bands.md` supplies arbitrarily wide comparison bands to both colours and satisfies the even-reflection transfer condition. In the original coordinates, every odd-step reference of at least six terms is confined near a sparse painted interval, and reflections from all sufficiently large such intervals miss every comparison band. The mod-4 restrictions in `proofs/rescaled-sparse-colouring.md` give linked bands in both colours in the divided coordinates.

The distinct family in `proofs/fixed-residue-link-obstruction.md` limits the common-bridge criterion with fixed anchors. In any fixed slice, the two anchors of a link bound the target step, which confines its second reference to one large run. The common bridge bounds the band's width by half the run's width, while successive links require points near opposite ends of the run. Arbitrarily wide local bands therefore do not guarantee a succession of linked bands with fixed anchors. The wider comparisons for separated omissions give a descent in each colour of every fixed slice.

## Arithmetic checks for the rescaled examples

The first loop checks the painted-interval gap, the bridge margins and the four source witnesses in both modulo-4 slices at scales 12 through 48. The second loop checks run widths, boundary shifts and the exclusion of neighbouring flips at scales 26 through 48. For each scale it tries both endpoints of each of the six independent shift ranges at the preceding, current and following scales. Each tested inequality is affine in those shifts, or a conjunction of affine inequalities, so the corners suffice at these scales.

The earlier width stress check with original anchor bound \(H=10^6\) stopped at scale 24. The first run can have width \(2^{24}/4-24^2-24=4{,}193{,}704\), less than \(8H\). Scale 26 suffices for the stronger numerical margin in the check. From there \(t^2+t\le D_t/2^{15}\) and \(H\le D_t/64\), so \(8(\Delta_j+H)\le D_t/8+D_t/4096\), below the width of either run in the link. Isolation within the flipped region for this \(H\) follows from the prescribed spacing at scales \(t\ge40\). The all-scale proof uses the width and spacing limits with arbitrary fixed \(H\).

```python
from itertools import product

for scale in range(12, 49):
    dyadic = 2**scale
    left, right = 3 * dyadic // 2, 7 * dyadic // 4
    width = right - left
    lower, upper = left + 3 * width // 8, left + 5 * width // 8
    bridge_lower = left + 7 * width // 16
    first_bridge = bridge_lower + (-bridge_lower) % 15
    assert first_bridge + 5 * 15 <= left + 9 * width // 16
    for bridge in range(first_bridge, first_bridge + 6 * 15, 15):
        for step in (3, 5):
            assert left + (-left) % step <= 3 * bridge - 2 * upper
            assert 3 * bridge - 2 * lower <= right - right % step
    first_source = lower + 3 + (3 - (lower + 3)) % 15
    for residue in (0, 2):
        assert 65 * 2**(scale + 2) < 64 * (4 * left + residue)
        assert 4 * right + residue < 2**(scale + 3)
        for anchor in (1, 6):
            assert 0 < 4 * anchor + residue < 2**12
            for source in range(first_source, first_source + 4 * 15, 15):
                assert lower + 3 <= source <= upper and source % 3 == 0
                reflected = 2 * source - anchor
                assert 2 * lower <= reflected <= 2 * upper and reflected % 5 == 0

anchor_bound = 10**6
for scale in range(26, 49):
    dyadic = 2**scale
    paint_lower = 89 * dyadic // 64
    paint_upper = 91 * dyadic // 64
    for endpoints in product((0, 1), repeat=6):
        cuts = {3 * (scale + 2): 2**(scale + 2)}
        for offset, nearby in enumerate(range(scale - 1, scale + 2)):
            base = 2**nearby
            first_shift = nearby**2 + endpoints[2 * offset] * nearby
            second_shift = nearby**2 + endpoints[2 * offset + 1] * nearby
            cuts[3 * nearby] = base
            cuts[3 * nearby + 1] = 5 * base // 4 - first_shift
            cuts[3 * nearby + 2] = 13 * base // 8 - second_shift
        first_run = 3 * scale
        assert cuts[first_run + 1] + anchor_bound < paint_lower
        assert paint_upper < cuts[first_run + 2] - anchor_bound
        for run in range(first_run, first_run + 3):
            lower, upper = cuts[run], cuts[run + 1]
            width = upper - lower
            target_width = cuts[run + 3] - cuts[run + 2]
            assert 0 < width < 2 * min(lower - cuts[run - 1], cuts[run + 2] - upper)
            displacement = cuts[run + 3] - 2 * lower
            assert 0 <= displacement <= scale**2 and 2 * upper <= cuts[run + 4]
            assert 8 * (displacement + anchor_bound) < min(width, target_width)
            if run == first_run:
                assert 2 * upper + width < 2 * paint_lower
            if run == first_run + 2:
                assert 2 * lower - width > 2 * paint_upper
```

## Growing windows from anchor collisions

The collision can force arbitrarily many inversions at the same midpoint. Fix the selected anchors in each colour before choosing the midpoint. In a putative enumeration, the prefix through the last selected anchor has a largest value. Common midpoints are unbounded, so choose them above that value. If the anchors change, take a new prefix bound. The numerical sizes of the anchors alone do not bound those prefixes.

For \(m\) selected anchors, the midpoint and its \(m\) reflections give \(n=m+1\) window values. After choosing the anchors with maximum \(H\), the midpoint can exceed \(n2^{n-1}H\), even as \(m\) increases. The size bound then guarantees feasibility for these internal and one-anchor constraints. Below that threshold, both isolated collision stars and collections of nearby midpoints and their reflections fit the two-band order of `proofs/two-band-anchored-feasibility.md` when the bands are narrow enough. Every AP in the full prefix and window is checked by that order.

The two examples in `proofs/collision-anchors-and-window-feasibility.md` give arbitrary finite-window feasibility for the selected collision anchors at every scale, including windows beyond the scope of the size bound in which the number of values grows linearly with the minimum. The first example realizes both collision orientations. The second realizes both parities of anchors in each colour. The exact witnesses and the AP-free orders are given in the proof. In both examples a direct chain of anchored comparisons with these anchors has uniformly bounded length. There are infeasible windows using other anchors, from the intact affine slices. Thus the failed inference is from the simultaneous collision constraints to incompatibility or an infinite chain for the anchors that witness them.

The record collision excludes sufficiently large nearby records of opposite colours. It does not supply such a pair. For the sparse example, the lists in `proofs/record-separation-from-collisions.md` realize this separation, reflect the entire prefix of each record into the other colour, and have AP-free stages. This test omits progressions crossing stages whose midpoints are not records.

### The modular search and order checks

The search moved two residues of opposite parity into each colour at sparse places, with the two colour changes of each pair at distance two. It tested modulus 8 and modulus 16. It required both collision outcomes for each pair in the base periodic pattern. It excluded any ordinary endpoint when the midpoint and an endpoint are from the moved classes. With only one moved endpoint, it sought one consistent bit preference at each binary prefix for all required ordinary residue comparisons. A second test used opposite collision orientations and required a common ordinary midpoint for both moved classes of each colour. This is a test of a specific residue-order construction.

The checks after the search verify the two written constructions on finite subsets, using the displayed orders and checking every AP in each tested set, including those that meet the selected prefix. They also check the congruences independently of that finite order test. A first implementation read only 20 digits and failed on \((2,1048578,2097154)\) in the first colouring. The comparison now includes every digit through the largest sampled value, including after a shift.

```python
from itertools import product


def preferences(base, anchors, modulus, require_common):
    if any((2 * middle - anchor) % modulus in base
           for middle, anchor in product(anchors, repeat=2)):
        return False
    digits = {}
    common = False
    for middle in sorted(base):
        endpoints = [(2 * middle - anchor) % modulus for anchor in anchors]
        common |= all(endpoint in base for endpoint in endpoints)
        for endpoint in endpoints:
            if endpoint not in base:
                continue
            differing = middle ^ endpoint
            assert differing
            digit = differing & -differing
            prefix = (digit, middle % digit)
            early = bool(endpoint & digit)
            if prefix in digits and digits[prefix] != early:
                return False
            digits[prefix] = early
    return common or not require_common


def collision_outcomes(first, second, anchor, modulus):
    return {(2 * middle - anchor) % modulus in first for middle in first
            if (middle + 1) % modulus in second}


def search(modulus, opposite_orientation):
    residues = set(range(modulus))
    for mask in range(1, (1 << modulus) - 1):
        first = {residue for residue in residues if mask & (1 << residue)}
        second = residues - first
        forward = {residue for residue in second if (residue + 2) % modulus in first}
        backward = {residue for residue in first if (residue + 2) % modulus in second}
        odd_starts = backward if opposite_orientation else forward
        for even, odd in product(sorted(forward), sorted(odd_starts)):
            if even % 2 or not odd % 2:
                continue
            odd_pair = (odd + 2) % modulus
            if opposite_orientation:
                first_anchors, second_anchors = (even, odd_pair), ((even + 2) % modulus, odd)
                odd_first, odd_second = second, first
            else:
                first_anchors, second_anchors = (even, odd), ((even + 2) % modulus, odd_pair)
                odd_first, odd_second = first, second
            if collision_outcomes(first, second, even, modulus) != {False, True}:
                continue
            if collision_outcomes(odd_first, odd_second, odd, modulus) != {False, True}:
                continue
            if (preferences(first, first_anchors, modulus, opposite_orientation)
                    and preferences(second, second_anchors, modulus, opposite_orientation)):
                return first, first_anchors, second_anchors
    return None


assert search(8, False) is None
assert search(16, False) == ({0, 1, 3, 6, 7, 8, 11, 12}, (4, 15), (6, 1))
assert search(8, True) is None
assert search(16, True) is None


def check_order(values, order):
    assert len(order) == len(values) and set(order) == values
    positions = {value: index for index, value in enumerate(order)}
    for middle in values:
        for left in values:
            if left >= middle:
                continue
            right = 2 * middle - left
            if right in values:
                assert (positions[left] < positions[middle]) == (positions[right] < positions[middle])


def digit_key(value, width):
    return tuple((value >> bit) & 1 for bit in range(width))


for mixed in (False, True):
    if mixed:
        modulus, base_first = 16, {0, 1, 3, 6, 7, 8, 11, 12}
        first_moves, second_moves = (4, 15), (6, 17)
        origin = 64
        first_order, second_order = (7, 3, 11, 1, 12, 0, 8, 6), (14, 2, 10, 4, 9, 5, 13, 15)
        cases = ((4, 24, True, True), (15, 24, True, True),
                 (4, 28, True, False), (15, 28, True, False))
    else:
        modulus, base_first = 8, {2, 3, 5, 6}
        first_moves, second_moves = (0, 4), (2,)
        origin = 32
        cases = ((0, 11, True, True), (0, 14, True, False),
                 (2, 9, False, False), (2, 12, False, True))
    moved_first = {origin**index + move for index in (1, 2, 3) for move in first_moves}
    moved_second = {origin**index + move for index in (1, 2, 3) for move in second_moves}

    def is_first(value):
        return value in moved_first or (value % modulus in base_first and value not in moved_second)

    sample = set(range(1, 601)) | moved_first | moved_second
    for start, residue, orientation, outcome in cases:
        for index in (1, 2, 3):
            anchor = origin**index + start
            middle = origin**4 + residue
            endpoint = 2 * middle - anchor
            assert is_first(anchor) == is_first(middle) == orientation
            assert is_first(anchor + 2) == is_first(middle + 1) == (not orientation)
            assert endpoint == 2 * (middle + 1) - (anchor + 2)
            assert is_first(endpoint) == outcome
            for value in (middle, middle + 1, endpoint):
                sample.update(range(value - 16, value + 17))
    width = (max(sample) + 2).bit_length()
    for first, exceptional, shift in ((True, moved_first, 0), (False, moved_second, 2)):
        values = {value for value in sample if is_first(value) == first}
        prefix = sorted(exceptional, reverse=True)[::2]
        if mixed:
            ranks = first_order if first else second_order
            ordinary = sorted(values - exceptional, key=lambda value: (
                ranks.index(value % modulus), digit_key(value >> 4, width)))
        else:
            ordinary = sorted(values - exceptional, key=lambda value: digit_key(value + shift, width))
        ordered = prefix + sorted(exceptional - set(prefix)) + ordinary
        check_order(values, ordered)
```

## Internal comparisons in distant windows with fixed anchors

Arbitrarily many points in a fixed number of bands of diameter \(o(\min W)\) still give full feasibility with a prescribed anchor prefix. The proof groups the columns of the anchored-window matrix by band and preserves every progression in the projected order. See `proofs/clustered-anchored-windows.md`.

Closing the initial window comparisons under midpoint implications and transitivity stalls whenever \(H<\min W=L\) and \(\max W<3L-2H\). For a pair \((y,2y-f)\) the AP implications would need the omitted anchor or the value \(3y-2f\ge3L-2H\). For two comparisons to compose, the second reflected value would be at least \(4L-3H\). This closure can miss infeasibility. The sparse windows in `proofs/sparse-fixed-anchor-windows.md` use two incompatible early parities, joined by progressively smaller radii. The exact modular check in that proof excludes the required progressions for the selected anchors in both collision examples. Their intact affine slices supply the windows for other anchors.

Requiring the next rung \(3y-2f\) can also fail for every fixed anchor in both colours despite intervals of simultaneous midpoints of increasing width. The shifted base-three example proves this for arbitrary \(y\) tending to infinity. It still contains the sparse two-anchor windows. See `proofs/shifted-base-three-anchored-ladders.md`.

### Fixed triples in the rotation test

For \(\alpha=\sqrt2-1\), the exploratory triples were \((1,3,6)\) and \((2,4,7)\) in the two colours. With each triple fixed first and the colour's window taken in \([P,3P]\), unconditional propagation found no contradiction at \(P=32,64,128,256,512,1024\). The full-order solver found feasible orders at \(P=32\), and reached the 20,000-node limit in both colours at \(P=64,128\). The replay below verifies feasible orders against every progression including the prefix. No classification is inferred from a node limit.

```python
from itertools import combinations
from math import isqrt
from runpy import run_path

reference = run_path('/data/slurm/ziyang/projects/JSP/refs/197/code/apsolver.py')
for colour, anchors in enumerate(((1, 3, 6), (2, 4, 7))):
    for lower in (32, 64, 128, 256, 512, 1024):
        values = {value for value in range(lower, 3 * lower + 1)
                  if isqrt(8 * value**2) % 2 == colour}
        assert all(isqrt(8 * anchor**2) % 2 == colour for anchor in anchors)
        comparisons = sorted({(2 * value - anchor, value) for value in values for anchor in anchors
                              if 2 * value - anchor in values})
        solver = reference['Solver'](values, comparisons)
        queue = [(solver.idx[before], solver.idx[after]) for before, after in comparisons]
        assert solver.prop(([0] * solver.n, [0] * solver.n), queue)
        if lower > 128:
            continue
        try:
            feasible = solver.solve(limit=20_000)
        except TimeoutError:
            assert lower in (64, 128) and solver.nodes == 20_001
            continue
        assert lower == 32 and feasible
        order = list(anchors) + [solver.W[index] for index in solver.order]
        assert len(order) == len(values) + len(anchors) and set(order) == values.union(anchors)
        positions = {value: index for index, value in enumerate(order)}
        for first, middle in combinations(sorted(positions), 2):
            last = 2 * middle - first
            if last in positions:
                assert (positions[first] < positions[middle]) == (positions[last] < positions[middle])
```

The analytic triangle uses different anchors and reaches exact infeasibility without a search. The example below verifies its arithmetic in both rotation colours for several growing scales. It verifies both endpoints of each whole comparison ladder in the lifted strip, so every intermediate phase is in the same interval by linearity. It also checks the parity and reflected-coefficient conditions needed for each comparison. A whole ladder with growing length through the third anchor cannot follow from the selected collisions of either earlier example, since such a ladder contains as many successive anchored doublings as its length allows and those examples have uniform bounds for the selected anchors.

```python
from itertools import product
from math import gcd, isqrt

def in_colour(point, colour):
    value, floor_value = point
    return (value > 0 and isqrt(2 * value**2) - value == floor_value
            and isqrt(8 * value**2) % 2 == colour)

def pell_vector(exponent):
    constant, radical = 1, 0
    for index in range(exponent):
        constant, radical = constant + 2 * radical, constant + radical
    return radical, constant - radical

positive, negative = pell_vector(21), pell_vector(22)
assert positive == (38613965, 15994428) and negative == (93222358, 38613965)
for colour, origin in enumerate(((1, 0), (2, 0))):
    def lift(point):
        return tuple(start + point[0] * plus + point[1] * minus
                     for start, plus, minus in zip(origin, positive, negative))

    first_anchor, second_anchor, third_anchor = (0, 0), (1, 0), (0, 1)
    assert all(in_colour(lift(anchor), colour) for anchor in (first_anchor, second_anchor, third_anchor))
    previous, current = (0, 1), (1, 2)
    sampled_minima = []
    for index in range(2, 13):
        previous, current = current, tuple(2 * last + first for first, last in zip(previous, current))
        for left, right in product(range(1, 25), range(1, 13)):
            across, along = (left * first + right * last for first, last in zip(previous, current))
            if gcd(left, right) == 1 and (across % 12, along % 12) == (2, 1):
                break
        else:
            raise AssertionError('no congruent primitive vector')
        assert gcd(across, along) == 1
        modulus = 3 * across + 2 * along
        multiplier = (modulus - 1) * pow(along, -1, 2 * modulus) % (2 * modulus)
        offset = (multiplier * along + 1) // modulus
        assert multiplier * along + 1 == offset * modulus and offset % 2 and multiplier % 2
        first_vertex = (multiplier * across, multiplier * along + 1)
        half_vertex = tuple(coordinate // 2 for coordinate in first_vertex)
        second_vertex = tuple(3 * coordinate for coordinate in half_vertex)
        third_vertex = ((multiplier + offset) * across, (multiplier + offset) * along + 1)
        assert tuple(coordinate % 4 for coordinate in first_vertex) == (2, 0)
        assert tuple(coordinate % 2 for coordinate in second_vertex) == second_anchor
        assert tuple(coordinate % 2 for coordinate in third_vertex) == third_anchor
        assert all(in_colour(lift(point), colour) for point in (half_vertex, first_vertex, second_vertex, third_vertex))
        smallest = lift(half_vertex)[0]
        for anchor, even, odd in ((second_anchor, second_vertex, third_vertex),
                                  (third_anchor, third_vertex, first_vertex)):
            even_ray = tuple(vertex - start for vertex, start in zip(even, anchor))
            odd_ray = tuple(vertex - start for vertex, start in zip(odd, anchor))
            even_index, odd_index = gcd(*even_ray), gcd(*odd_ray)
            step = tuple(coordinate // even_index for coordinate in even_ray)
            assert tuple(odd_index * coordinate for coordinate in step) == odd_ray
            assert even_index % 2 == 0 and odd_index % 2 == 1
            last_index = 2 * max(even_index, odd_index)
            assert 1 <= 2 * odd_index - even_index <= last_index
            first_term = lift(tuple(start + coordinate for start, coordinate in zip(anchor, step)))
            last_term = lift(tuple(start + last_index * coordinate for start, coordinate in zip(anchor, step)))
            assert in_colour(first_term, colour) and in_colour(last_term, colour)
            assert first_term[0] < last_term[0]
            smallest = min(smallest, first_term[0])
        assert smallest > 2 * max(lift(anchor)[0] for anchor in (first_anchor, second_anchor, third_anchor))
        if index in (2, 4, 6, 10, 12):
            sampled_minima.append(smallest)
    assert sampled_minima == [value + colour for value in
                              (6783749287, 26591657425, 196792707007, 7720955499583, 30642227756065)]
```

### Two simultaneous phases

The positive affine projection extends to a single class in a box of several phase coordinates. It makes every prescribed number of fixed anchors insufficient for some nonpermutable set. See `proofs/anchor-count-in-phase-boxes.md`. Extending an exact shared lift to both colours fails. A dense two-coordinate orbit contains shifted grids where a monochromatic progression must wrap in at least one phase coordinate. The full certificate is in `proofs/two-phase-lift-obstruction.md`. This verifies the finite grid step independently by propagation in the three cases after colour exchange and coordinate symmetry.

```python
from itertools import combinations, product

points = tuple(product(range(5), repeat=2))
progressions = []
for first, last in combinations(points, 2):
    if not all((left + right) % 2 == 0 for left, right in zip(first, last)):
        continue
    if not any((right - left) % 4 for left, right in zip(first, last)):
        continue
    middle = tuple((left + right) // 2 for left, right in zip(first, last))
    progressions.append((first, middle, last))
assert len(progressions) == 60

def has_conflict(assignments):
    while True:
        known = len(assignments)
        for progression in progressions:
            colours = {assignments[point] for point in progression if point in assignments}
            missing = [point for point in progression if point not in assignments]
            if len(colours) == 1:
                if not missing:
                    return True
                if len(missing) == 1:
                    assignments[missing[0]] = 1 - next(iter(colours))
        if known == len(assignments):
            return False

for west, south in ((0, 0), (0, 1), (1, 1)):
    assert has_conflict({(2, 2): 0, (1, 2): west, (2, 1): south})
```

### Trimming the comparison ladders

The rotation triangle also works on truncated bands without next-rung completions. In the original normalized two-anchor template with \(P=20\), adjoining either orientation of the centre comparison to the anchor comparisons still gives consistent unit propagation at \(k=1,2,3,6,10,14\). The phase argument and the smaller-radius implication supply additional comparisons. For the rotation triangle, increasing \(q\) allows the use of the separated-hole comparison, provided the three target triples are retained. The proofs are in `proofs/sparse-fixed-anchor-windows.md` and `proofs/narrow-rotation-windows.md`.

The selected collision anchors still exclude the triangle template. When all three agree modulo 4 in the first example or modulo 16 in the second, every lattice step in the template is an integer combination of anchor differences. Hence all the required triples with an anchor lie in an AP-free exceptional set. For mixed anchor parities in the second example, at least one of the three cyclic edges moves from an even target in the parity of one anchor to an odd target in the parity of a different anchor. On its line the step in the original integers is odd. Its reference progression includes an unchanged opposite-colour residue every 16 terms. Such missing points cannot be covered by separated blocks of size \(B\) with separation \(800(B+1)\) in a coefficient band of width at least \(500(B+1)\). The consecutive copies of that residue are only 16 steps apart, so they would all have to lie in one block longer than \(B\).

An arbitrary colouring need not supply even one intact band of coefficients \([P,2P+18]\) with step tending to infinity. Colour \([2^j,2^{j+1})\) by parity of \(j\). If \(f\) is fixed and \(18t>f\), the first and last terms of the proposed band are \(x=f+Pt\) and \(2x+18t-f>2x\). For \(x\in[2^j,2^{j+1})\), the first term reaching \(2^{j+1}\) lies below \(2^{j+2}\), since \(P\ge1\) and \(t<x\). That term has the opposite colour. Nevertheless every fixed finite set of anchors in one colour has the starts of late runs of its colour as common midpoints. This example still gives incompatible windows of the full late runs using two consecutive anchors at least 40. In the trimmed core, choose an early mod-4 value among the four values beginning four steps into the run and reflect it using the late-parity anchor. The reflection stays in the core and must follow the chosen value, contradicting the anchor comparison. Thus allowing bounded steps matters when attempting to derive complete comparison bands from collisions.

Allowing bounded steps and separated omissions still does not give the required bands for arbitrary colours. Set \(a_j=(3/2)^j\) for \(j\ge0\) and colour \([a_j,a_{j+1})\cap\mathbb N\) by parity of \(j\). For any fixed finite anchors in one colour, all integers in \([6a_j/5,7a_j/5]\) in sufficiently late matching runs are simultaneous midpoints. Their reflections lie in \([a_{j+2},a_{j+3})\) because \(9/4<12/5<14/5<27/8\) and the anchor offsets are fixed.

Fix an anchor \(f\), a deletion bound \(B\ge0\), and \(D=B+1\). Consider coefficients from \(P\) through \(2P\) with \(P\ge20D\) and step \(t\ge1\). Its range is \([x,2x-f]\) where \(x=f+Pt\). For all large \(x\) this range contains a half-open interval of length \(x/10\) in the colour opposite to that of \(f\). If \(x\) is in a matching run, the next boundary \(a_{j+1}\) is at most \(3x/2\), and the following opposite run has width at least \(x/2\). If \(x\) is in an opposite run that still extends at least \(x/10\) to the right, use that run. Otherwise the next boundary is less than \(11x/10\), and the next opposite run starts below \(33x/20\) and has width at least \(x/2\). In each case the claimed portion is inside \([x,2x-f]\) once \(x>10f\). Since \(t<x/P\), this part contains at least \(B+1\) consecutive coefficient positions, all of the opposite colour. This excludes an intact band when \(B=0\), and excludes retaining the band by separated omissions of length at most \(B\) when \(B\ge1\). The same calculation applies in every fixed affine slice by mapping its coefficient bands back to the original integers. Thus even arbitrarily long common-midpoint intervals fail to force an individual comparison band in the trimmed triangle, before there is a question of aligning three bands.

Two reflections into a target interval still rule out both colours of the ratio-\(3/2\) example. See `proofs/comparison-with-an-internal-reflection.md`. In any fixed affine slice containing a selected collision anchor, a sufficiently long intact target would contain three successive hits of that anchor's residue modulo 4 in the first example or modulo 16 in the second. These equally spaced hits would form an AP inside the exceptional set of that colour, which is AP-free. This checks the limitation even after rescaling. With other anchors in the intact slices, the criterion applies by the same geometry in slice coordinates.

The target-interval hypothesis is also not automatic. For an irrational-rotation colour and fixed finite anchors whose phases have minimum \(u\) and maximum \(v\) in its phase half \(I\), choose common midpoints of phase in the interior of \((I+v)/2\cap(I+u)/2\). This is a positive-length interval in \(I\), since \(v-u<1/2\). All the reflected phases stay in \(I\). For any fixed modulus, however, the rotation in the slice is irrational and the consecutive run lengths in the slice are bounded. A finite family of translates of an open interval inside the opposite half covers the phase circle, by density and compactness. This bounds the wait to the opposite colour uniformly from any starting phase. The triangle works in these colourings because it uses steps growing with the window.

The following replay checks the conditional propagation test and the arithmetic for the truncated triangle with \(q=128\) and \(\alpha=\sqrt2-1\). For the truncated bands the endpoint check in the lifted strip certifies every intermediate phase, and the listed index checks certify the interior comparisons. The samples do not use full-order search.

```python
from itertools import product
from math import gcd, isqrt
from runpy import run_path

solver_type = run_path('/data/slurm/ziyang/projects/JSP/refs/197/code/apsolver.py')['Solver']
for exponent in (1, 2, 3, 6, 10, 14):
    step = 3**exponent
    centres = (22 * step, 22 * step + 1)
    values = {offset + index * step for offset in (0, 1) for index in range(20, 59)}
    values.update(centre + sign * 3**index for centre, sign, index in product(centres, (-1, 1), range(exponent)))
    assert len(values) == 76 + 4 * exponent
    comparisons = {(2 * value - anchor, value) for value in values for anchor in (0, 1)
                   if 2 * value - anchor in values}
    for branch in (centres, centres[::-1]):
        solver = solver_type(values, sorted(comparisons | {branch}))
        queue = [(solver.idx[before], solver.idx[after]) for before, after in solver.forced]
        assert solver.prop(([0] * solver.n, [0] * solver.n), queue)

def pell_vector(exponent):
    constant, radical = 1, 0
    for index in range(exponent):
        constant, radical = constant + 2 * radical, constant + radical
    return radical, constant - radical

def in_colour(point, colour):
    number, floor_value = point
    return (number > 0 and isqrt(2 * number**2) - number == floor_value
            and isqrt(8 * number**2) % 2 == colour)

denominator, numerator = 128, 129
congruence = 2 * denominator * numerator
positive, negative = pell_vector(201), pell_vector(202)
previous, current = (0, 1), (1, 2)
samples = []
for index in range(2, 21):
    previous, current = current, tuple(2 * last + first for first, last in zip(previous, current))
    if index not in (2, 4, 6, 8, 12, 16, 20):
        continue
    determinant = previous[0] * current[1] - previous[1] * current[0]
    assert abs(determinant) == 1
    left = (determinant * (denominator * current[1] - current[0]) - 1) % congruence + 1
    right = (determinant * (previous[0] - denominator * previous[1]) - 1) % congruence + 1
    while gcd(left, right) != 1:
        left += congruence
        assert left <= congruence**2
    across, along = (left * first + right * last for first, last in zip(previous, current))
    assert (across % congruence, along % congruence) == (denominator, 1) and gcd(across, along) == 1
    modulus = numerator * across + denominator * along
    multiplier = (modulus - 1) * pow(along, -1, 2 * modulus) % (2 * modulus)
    offset = (multiplier * along + 1) // modulus
    assert offset % 2 and multiplier % 2 and offset * modulus == multiplier * along + 1
    first_vertex = (multiplier * across, multiplier * along + 1)
    assert tuple(coordinate % (2 * denominator) for coordinate in first_vertex) == (denominator, 0)
    second_vertex = tuple(numerator * (coordinate // denominator) for coordinate in first_vertex)
    third_vertex = ((multiplier + offset) * across, (multiplier + offset) * along + 1)
    scale = multiplier * (across * positive[0] + along * negative[0])
    for colour, origin in enumerate(((1, 0), (2, 0))):
        def lift(point):
            return tuple(start + point[0] * plus + point[1] * minus
                         for start, plus, minus in zip(origin, positive, negative))

        anchors = ((0, 0), (1, 0), (0, 1))
        minima, maxima = [], []
        vertices = (first_vertex, second_vertex, third_vertex)
        for anchor, even, odd in zip(anchors, vertices, (second_vertex, third_vertex, first_vertex)):
            even_ray = tuple(vertex - start for vertex, start in zip(even, anchor))
            odd_ray = tuple(vertex - start for vertex, start in zip(odd, anchor))
            even_index, odd_index = gcd(*even_ray), gcd(*odd_ray)
            direction = tuple(coordinate // even_index for coordinate in even_ray)
            assert tuple(odd_index * coordinate for coordinate in direction) == odd_ray
            assert even_index % 2 == 0 and odd_index % 2 == 1
            anchor_value = lift(anchor)[0]
            step = lift(direction)[0] - origin[0]
            assert 0 < 100 * step < scale and in_colour(lift(anchor), colour)
            first = (3 * scale - 4 * anchor_value + 4 * step - 1) // (4 * step)
            last = 2 * first + 18
            assert first + 4 <= min(even_index, odd_index, 2 * odd_index - even_index)
            assert max(even_index, odd_index, 2 * odd_index - even_index) <= last - 4
            ends = [lift(tuple(start + coefficient * coordinate for start, coordinate in zip(anchor, direction)))
                    for coefficient in (first, last)]
            assert all(in_colour(point, colour) for point in ends)
            minima.append(ends[0][0])
            maxima.append(ends[1][0])
        assert 10 * max(maxima) < 23 * min(minima)
        assert max(maxima) < 3 * min(minima) - 2 * max(lift(anchor)[0] for anchor in anchors)
        if colour == 0:
            samples.append(len(str(min(minima))))
assert samples == [90, 91, 93, 95, 97, 101, 104]

from fractions import Fraction
from math import ceil, floor

for exponent in range(20, 26):
    scale = Fraction(3, 2)**exponent
    early_scale = Fraction(3, 2)**(6 + exponent % 2)
    first_anchor = ceil(early_scale)
    anchors = (first_anchor, first_anchor + 1)
    assert anchors[-1] < Fraction(3, 2) * early_scale
    source = range(ceil(13 * scale / 10), floor(27 * scale / 20) + 1)
    middles = range(ceil(23 * scale / 10), floor(58 * scale / 25) + 1)
    target = range(ceil(9 * scale / 4) + 20, ceil(27 * scale / 8) - 20)
    assert len(source) >= 16 and len(middles) >= 8
    for early_class in range(4):
        late_anchor = next(anchor for anchor in anchors if anchor % 2 != early_class % 2)
        for divided_class in range(4):
            early_mod_sixteen = early_class + 4 * divided_class
            late_mod_eight = (early_mod_sixteen + 4) % 8
            middle = next(value for value in middles if value % 8 == late_mod_eight)
            value = next(value for value in source if (2 * middle - value) % 16 == early_mod_sixteen)
            assert late_anchor < value < middle
            assert middle in target and 2 * middle - value in target and 2 * value - late_anchor in target
```
