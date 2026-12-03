# Four doubling cores with arbitrary colours near their boundaries

**PROVED**

Suppose there are arbitrarily large real numbers $a$ such that all the integers in each of the four intervals
\[
I_j=2^j a[1.001,1.999],\qquad j=-1,0,1,2,
\]
have one colour, with opposite colours in successive intervals. The colours of all other integers may be arbitrary. Then the two colours cannot both have AP-free enumerations.

## Comparing points outside a core

Let $I$ be an interval of one colour growing with $a$. Suppose real windows $Y,Z$ have corresponding positive-width midpoint windows $M_Y,M_Z$ inside $I$. Assume that $2h-y$ is inside $I$ whenever $y\in Y$ and $h\in M_Y$, and likewise for $Z,M_Z$. Also assume that $2h-h'$ is inside $I$ whenever $h\in M_Y$ and $h'\in M_Z$. All these inclusions are to have margins growing with $a$, and the widths of the midpoint windows grow with $a$.

In any fixed residue class of modulus a power of two, subtract its representative and divide by that modulus. The core in the divided coordinates is again an intact interval. It specifies a preferred bit at each node of its residue tree, by the adjacent comparisons in the corresponding divided interval. Work in the coordinates of a fixed node. Write $P_1$ for its preferred parity and $Q_1$ for the other parity. For $i\ge1$ let $P_{i+1}$ and $Q_{i+1}$ be the preferred child of $P_i$ and $Q_i$, respectively. For fixed positive $s,t$, the following comparison holds when $y,z$ have the core colour and sufficiently large $a$:
\[
y\in Y\cap(P_s\setminus P_{s+1}),\qquad
z\in Z\cap(Q_t\setminus Q_{t+1})
\quad\Longrightarrow\quad y\prec z.
\]
Here the windows are understood in the same divided coordinates. Choose $h_z\in M_Z\cap(Q_{t+2}\setminus Q_{t+3})$. The reflected point $2h_z-z$ lies in $Q_t\setminus Q_{t+1}$. The early mod-4 comparison of `interval-order.md` in the divided interval for $Q_t$ gives $h_z\prec 2h_z-z$, hence $h_z\prec z$.

If $s\ge2$, choose $h_y\in M_Y$ such that $2h_y-y\in P_{s+1}$. This is one congruence modulo $2^s$ for $h_y$. Since $y$ matches $P_s$ and differs from $P_{s+1}$ at bit $s$, the congruence puts $h_y$ in $P_{s-1}\setminus P_s$. Thus $2h_y-y\prec h_y$ by the early mod-4 comparison in $P_{s-1}$, giving $y\prec h_y$. This midpoint has parity $P_1$, and $h_z$ has parity $Q_1$. The odd-radius comparison for the intact progression containing $h_z,h_y,2h_y-h_z$ gives $h_y\prec h_z$.

If $s=1$, take $h_y\in M_Y\cap Q_{t+4}$. It has parity opposite to $y$, so $2h_y-y$ agrees with $y$ in parity and flips its next bit. Consequently $2h_y-y\in P_2$, and the early mod-4 comparison at the root gives $y\prec h_y$. The comparison inside $Q_{t+2}$ gives $h_y\prec h_z$. In both cases $y\prec h_y\prec h_z\prec z$. Each midpoint and each internal reflection has growing margins in the core, sufficient after any of the finitely many rescalings at fixed depths.

In particular, fix two distinct residues modulo 4 and a colour with a reference core. Take their first differing bit in the preference tree. If the first residue is preferred to the second there, use this common node to compare the first as a source in $Y$ with the second as a target in $Z$. For any fixed $K\ge3$, at most one refinement modulo $2^K$ of the source residue fails to have a departure from the $P$ path before level $K$ of the full residue tree. The corresponding exclusion for the target is at most one refinement along the $Q$ path. Every pair in the remaining refined residues has the asserted comparison, using preferences through depth $K+4$. The same observation applies to a comparison whose two residues were specified modulo 2.

## Reference cores at the two boundaries

Use $Y=a[0.99,1.01]$ and $Z=2a[0.99,1.01]$. For the colour of $I_0$, take $I_0$ as the reference core and midpoint windows $a[1.42,1.44]$ and $a[1.56,1.58]$. For the other colour, use $I_1$ as the core and $a[2.20,2.25]$ as both midpoint windows. The reflected points and the reflection of one midpoint through the other lie strictly inside the specified cores with margins proportional to $a$, as follows by substituting the endpoints. At the second boundary use the same construction with $2a$ in place of $a$ and cores $I_1,I_2$.

For any fixed depth the preferred bits used in these two comparisons agree for each colour between the two boundaries. One colour uses $I_1$ both times. For the other, the gap between $I_0$ and $I_2$ is smaller than the width of $I_2$ by a positive multiple of $a$. In each fixed residue class through the required depth, subtract its representative and divide by its modulus. The gap and width still satisfy this inequality with a growing difference. The bridge comparison of `asymptotically-geometric-runs.md` aligns the preferred parity of these two divided intervals for all sufficiently large $a$. Applying this at each of the finitely many nodes aligns the preferences through the chosen depth.

In a putative solution both colours occur infinitely often in every affine residue. Otherwise the other colour contains a whole arithmetic tail, which cannot have an AP-free enumeration. Indeed, in its divided coordinates take the first entry $x$ and the first later entry $y>x$. The entry $2y-x$ occurs after $y$. This also shows why the choice of the old anchors below is possible in every required congruence class.

Set $M=2^8$. The choices below use the aligned preferences through depth 12. There are finitely many possible such preferences and two possible colour orientations of $I_{-1},I_0$. Fix anchors for each case before choosing sufficiently large $a$. The union of the anchor sets is finite, so all the witnesses near $a,2a,4a$ come after every one of their own-colour anchors. An anchored progression with midpoint $y$ and reflection $z=2y-f$ therefore forces $z\prec y$ whenever all three are in that colour. When the midpoint and reflection are in compared residues with $y\prec z$, the reflection must instead have the other colour.

## Forcing a transition across the first boundary

Suppose the two colours have the same preferred bit at one of the first three nodes, the root or either parity node. In the preferred child choose a residue $r\pmod M$, and in the other child choose $w\pmod M$, so the outside-core comparison gives $y\prec z$ for both colours when $y\in Y$ is in residue $r$ and $z\in Z$ is in residue $w$. There are at least $M/4$ refinements per child and at most two excluded refinements for each choice.

Let $C$ be the colour of $I_{-1}$ and $D$ that of $I_0$. Take anchors $f,f+2M$ of colours $C,D$ in a progression of step $2M$ contained in the residue $2r-w\pmod M$. A transition in this direction exists in that progression because each colour occurs infinitely often there. If $y,y+M$ in residue $r$ have colours $C,D$ and lie in $a[0.995,1.005]$, their common reflection $z=2y-f=2(y+M)-(f+2M)$ lies in $Z$ in residue $w$ for sufficiently large $a$. Either colour of $z$ conflicts with its source comparison and anchor. Thus this transition is prohibited along the residue $r$ throughout $a[0.995,1.005]$.

In the remaining case the colours have opposite preferences at all three nodes, so their orders on the residues modulo 4 are reverses. Use colours $C,D$ as above. Choose three distinct residues in the order $v,r,w$ of colour $C$. Refine them modulo $M$, retaining the notation $v,r,w$, so the localized comparisons apply from $r$ to $w$ and from $v$ to $r$ in colour $C$, and from $r$ to $v$ and from $w$ to $r$ in colour $D$. Each role excludes at most one refinement and there are four roles for $r$ and two each for $v,w$. Thus the refinements can be chosen simultaneously.

For a source of colour $C$ in residue $r$, use an anchor $f$ of colour $C$ in residue $2r-w$ and then an anchor $g$ of colour $D$ in residue $2w-r$. The first reflection is in residue $w$ and must have colour $D$. The second is in residue $r$ and must have colour $C$. Likewise for a source of colour $D$ in residue $r$, use anchors $f'$ of colour $D$ in residue $2r-v$ and $g'$ of colour $C$ in residue $2v-r$. These reflections pass through colour $C$ in residue $v$ and return to colour $D$ in residue $r$. In both cases sources in $a[0.995,1.005]$ and the intermediate and final points are in the specified windows at the two boundaries for large $a$.

Choose $f,g,f'$ first, and then take $g'$ so that $2f'+g'\equiv2f+g\pmod{4M}$ and $2f'+g'>2f+g$. The congruence is compatible with $g'\equiv2v-r\pmod M$ because $2f+g\equiv3r\pmod M$. Both the colour and the congruence can be met at arbitrarily large $g'$. Put $h=(2f'+g'-2f-g)/4$, a positive multiple of $M$. For a source $y$ of colour $C$ in residue $r$ and $y+h$ of colour $D$, their second reflections would coincide at $4y-2f-g$. The forced colours there differ. Hence the transition from $C$ to $D$ is prohibited along step $h$ throughout the source interval.

In either case the prohibited step is a fixed positive multiple of $M$. Take an affine residue of this step in residue $r$. For sufficiently large $a$, it has a point in $a[0.995,0.996]\subset I_{-1}$ and one in $a[1.004,1.005]\subset I_0$. The former has colour $C$, the latter $D$. The intervening progression stays in $a[0.995,1.005]$ and contains the prohibited transition. This proves the assertion. $\square$
