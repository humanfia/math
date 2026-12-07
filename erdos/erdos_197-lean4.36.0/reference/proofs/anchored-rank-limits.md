# Fixed anchor comparisons in rank limits

**PROVED**

Retain the rank labels from `measurable-rank-limit.md`. Before choosing the auxiliary phase seed, write $p_C(x,\xi)$ for the conditional weight of colour $C$. Where $p_C>0$, write $r_C(x,\xi)$ for its unique conditional rank. The phase group and the subsequence can be chosen with a point $\delta\in G$ such that the following hold.

For a fixed anchor $a$ of colour $C$, put $T_a(x,\xi)=(2x,2\xi-a\delta)$. Almost everywhere where the two conditional ranks exist and $r_C(T_a(x,\xi))>r_C(x,\xi)$, one has
\[
p_C(x,\xi)+p_C(T_a(x,\xi))\le1.
\]
For two anchors $a$ of colour $C$ and $b=a+2h$ of the other colour $D$, put $S_h(x,\xi)=(x,\xi+h\delta)$. Where both source ranks exist and are smaller than the corresponding target ranks at $T_a(x,\xi)$, the conditional event of colour $C$ at the source and $D$ at its shift by $h$ has probability zero. This assertion uses a joint law of labels at these translated points. In particular,
\[
p_C(x,\xi)\le p_C(S_h(x,\xi)).
\]
If a target colour has zero weight, the condition of a strict rank increase for that colour can be omitted.

## Affine transport of marginals

In the frequency construction of `three-term-progression-scaling-limit.md`, close the frequency sequences under taking halves in addition to forming a group. At each step include one half of each current sequence, choosing a dyadic representative at every index. Adding the constant $1/2$ supplies the other half. Also include $\lfloor N_j/q\rfloor/N_j$ for every integer $q\ge2$ and require eventual constancy of each $N_j$ modulo $q$ along the diagonal subsequence. This produces a countable group with the same denominator bounds for each individual sequence. The Fourier approximation still uses the original top frequency sequences. If the constant remainder modulo $q$ is $s$, then $q$ times the new sequence is $-s/N_j$ modulo one and its real drift is $-s/q$. Its adjusted phase therefore reads the exact residue modulo $q$ at all sufficiently large indices. Along the diagonal subsequence also require that each frequency sequence converge modulo one. Evaluation at its limit is a homomorphism into the circle and annihilates $D$, the subgroup of frequencies of scale $1/N_j$. Let $\delta$ be the corresponding member of $G$. For each fixed integer $a$, the ambient phase points $\omega_j(a)$ converge to $a\delta$.

The character group $\Gamma/D$ is divisible by two and its elements killed by two are exactly zero and the constant $1/2$. For the latter assertion, $2\gamma_j=s/N_j\pmod1$ eventually implies $\gamma_j=s/(2N_j)+t_j/2\pmod1$ with $t_j\in\{0,1\}$. The convergence modulo one makes $t_j$ eventually constant. These facts give an injective doubling map $G\to G$ whose image is the kernel of the character $1/2$. For injectivity, a homomorphism zero on the doubles in $\Gamma/D$ is zero everywhere. For the image assertion, a homomorphism vanishing on the elements killed by two can be divided by two by assigning to $2\gamma$ the original value at $\gamma$. Consequently $T_a$ carries $dx\,d\xi$ bijectively onto the restriction of $dz\,d\eta$ to the phase of parity $a$. The real map divides the density by two and the phase map multiplies it by two on that coset.

If a label $u_j(n)$ has limit density $U(x,\xi)$, then $u_j(n+h)$ has marginal limit $U(S_h(x,\xi))$. Indeed a change to index $n+h$ shifts the real coordinate by $h/N_j$ and the phase by $\omega_j(h)$. The label $u_j(2n-a)$ has marginal limit $U(T_a(x,\xi))$. To see this, take any weak limit of the measures on $(n/N_j,\omega_j(n))$ weighted by $u_j(2n-a)$. Push forward to the coordinates at $2n-a$, using phase additivity and the vanishing real shift $a/N_j$. The resulting measure is the weak limit of $u_j$ restricted to residue $a$ modulo two. This is $U$ times the indicator of the phase coset. The injectivity and measure transport of $T_a$ identify the original weak limit. These arguments apply on bounded positive real bands, whose boundaries are null for all marginal limits.

## Joint labels and the constraints

Include indicator labels of all finite combinations of dyadic rank bins and colours at fixed integer shifts and at arguments $2n-a$. As in the construction of the rank law, finite refinement identities give joint probability laws on almost every real and phase point. The marginals are exactly the laws just transported. All rank endpoint exceptions have measure zero. Each anchored comparison holds at sufficiently large $n$, since the anchor precedes every value outside a finite prefix of its colour. Thus if $n$ and $2n-a$ both have colour $C$, the latter rank is smaller than the former. Whenever the conditional ranks strictly increase and both colours are $C$, a pair of separated dyadic bins detects the increase. Its joint law has measure zero by the integer constraint. The two events of colour $C$ are therefore disjoint in that joint law, giving the first inequality.

For the two anchors, the two sources $n$ and $n+h$ have the common reflection $2n-a=2(n+h)-b$. If these sources have colours $C,D$, the target has one of those colours. A rank increase in that colour is forbidden by the corresponding anchored comparison. Therefore the two source events cannot occur together on the stated rank-increase region. If a target colour has zero conditional probability it cannot supply an exception. Subtracting the probability of $D$ at the shifted point from one gives the stated inequality. $\square$
