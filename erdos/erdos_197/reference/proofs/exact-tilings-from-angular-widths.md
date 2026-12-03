# Convexity of neighbouring widths forces an exact angular tiling

**PROVED**

Use the hypotheses of `near-maximal-angular-tilings.md` for a family of real lines with common width bound $L$. There is a threshold $\theta<L$ such that any line in the family with a pure interval of width greater than $\theta$ is tiled by consecutive pure intervals of equal width with alternating colours. In particular, if the line has pure widths approaching $L$, the tile width is $L$.

## Neighbours of a large maximal interval

An open pure interval of positive width is contained in a unique maximal open pure interval of its colour. The union of all pure intervals of its colour meeting the given interval is pure and is an interval. Its width is at most $L$. Two different maximal pure intervals have disjoint interiors, since either their colours differ or their union would still be pure. Work with a maximal interval $I=(a,b)$ of colour $C$ and width $w$ close to $L$. Use its component $(u,v)$ and the sets $P,Q$ of the earlier note. Let $d=2w-L$.

The boundary intervals $(u,u+d)$ and $(v-d,v)$ extend to maximal intervals $J_-,J_+$ of the opposite colour. They have the forms $(u,p_-)$ and $(p_+,v)$ with $p_-,p_+\in P$. Indeed $u,v\in Q$ and within $(u,v)$ only $P$ can support $C$. The maximality of the opposite intervals gives a point of its essential support at their inner endpoints. These endpoints lie strictly in $(u,v)$ since $(u,v)$ contains $I$ at distance at least $d$ from both boundaries and $w+2d>L$ when $w$ is close to $L$. The lengths $h_-,h_+$ of the opposite intervals are between $d$ and $L$. Their interiors lie entirely to the left and right of $I$ respectively.

Along any sequence with $w\to L$, the estimates from `near-maximal-angular-tilings.md` give $u=a-L+o(1)$ and $v=a+2L+o(1)$. In the proof there, the component of $(v-d,v)$ has left boundary $a+o(1)$. This is also the component of $J_+$, since these intervals have the same rank and overlap. Its left opposite boundary interval has length $2h_+-L=L+o(1)$ and starts at $a+o(1)$, so it overlaps $I$. Its maximal pure extension is $I$. The corresponding right neighbour of $J_-$ is also $I$, by the reversed argument. These reciprocities hold uniformly for all $w$ sufficiently close to $L$, since otherwise a sequence with $w\to L$ would contradict the overlap estimates. In these statements the neighbours of $J_+$ or $J_-$ are defined by their own component and separation bound, regardless of whether their width exceeds a given threshold.

The midpoint tests with $p_-$ and $u$ give an opposite pure interval
\[
(2I-p_-)\cap(2I-u)=(2a-u,2b-p_-).
\]
It has width $2w-h_-$. Its endpoints are $a+L+o(1)$ and $a+2L+o(1)$ as $w\to L$, so it overlaps $J_+$. Maximality gives its containment in $J_+$. Again the overlap holds uniformly for all $w$ sufficiently close to $L$. Therefore
\[
 h_-+h_+\ge 2w.
\]
Choose $\theta<L$ sufficiently close to $L$ that both reciprocity and containment hold for every maximal pure interval of width greater than $\theta$. In particular take $2\theta-L>L/2$, so that the neighbours of such intervals also have well-defined components and the boundary interval operation.

## Sequences of large intervals

On a line with a maximal interval of width greater than $\theta$, follow its right and left neighbours as long as their widths exceed $\theta$. The intervals encountered are ordered from left to right, and reciprocity means that the two neighbour operations reverse one another between successive intervals. A finite end has a further neighbour of width at most $\theta$. On the resulting ordered sequence of widths, the successive differences are nondecreasing at every interval of width greater than $\theta$, by the displayed inequality.

If there are two finite ends, include the two additional widths at most $\theta$. A finite convex sequence has maximum at a boundary, which would bound all widths by $\theta$. If there is just one finite end, list the sequence away from that end, including its additional neighbour. The first difference is strictly positive and all later differences are at least as large. This would make widths unbounded. Thus the sequence extends in both directions. A bounded convex sequence indexed by all integers is constant, since a nonzero difference would make the sequence unbounded on one side. All the widths in the sequence are one number $w_* >\theta$.

For each such interval $I$ both neighbours now have the same width as $I$. The reflected interval contained in the right neighbour also has that width, so they coincide. Comparing their endpoints gives $u+v=a+b$. In particular $J_-$ and $J_+$ are translates of $I$ by $-\delta$ and $\delta$, with $\delta=a-u\ge w_*$. Reciprocity at the next interval gives the same $\delta$ there. Iteration gives alternating intervals $I+k\delta$ with components $(a+(k-1)\delta,b+(k+1)\delta)$ for all integers $k$.

Every maximal pure interval of width greater than $\theta$ now has its centre at the centre of its component, because the same argument can start at that interval. In particular there is at most one such maximal interval of a colour in any one component of a specified rank in that colour.

## The intervals are consecutive

Suppose $\delta>w_*$. The left boundary $p=a+\delta$ of the opposite interval $I+\delta$ belongs to the essential support $P$ of the first interval's rank, by the inner endpoint conclusion above. Reflect $I$ through midpoints approaching $p$ in that rank's support. The adjacent-tie rule with a pure endpoint gives that $2p-I$ contains no supported different rank of colour $C$ up to a null set. Its interval is $(a+2\delta-w_*,a+2\delta)$. It lies within the component for $I+2\delta$ since $\delta>w_*$. The components of $I$ and $I+2\delta$ overlap and are distinct, so their rank labels differ. Thus $2p-I$ is pure in the opposite colour and also lies in the opposite component of $I+\delta$. Its maximal pure extension has width at least $w_*>\theta$ and that extension stays in the component of $I+\delta$. Indeed the rank is constant on the extension and agrees with the component rank on $2p-I$. Hence the extension cannot meet the essential support of any different rank in its interior. By uniqueness in the component, the extension is $I+\delta$. This is impossible since the two intervals $2p-I$ and $I+\delta$ have the same width and their starting points differ by $\delta-w_*>0$. Therefore $\delta=w_*$ and the alternating sequence tiles the line. $\square$
