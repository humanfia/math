# Uniform bounds for fixed-anchor chains in the half-interval colourings

**PROVED**

Fix irrational \(p>0\) and a finite set \(F\subseteq\mathbb N\). There is a bound depending only on \(p,F\) on the length of a strictly increasing chain \(u_{k+1}=2u_k-f_k\), with \(f_k\in F\), that stays in a single log-periodic half-interval class. The bound is uniform in the phase.

## Proof

The empty \(F\) is immediate. Otherwise take \(H=\max F\) and set \(\alpha=1/p\). If the chain starts at \(u_0>H\), iteration gives
\[
u_0-H\le \frac{u_k}{2^k}=u_0-\sum_{j=0}^{k-1}\frac{f_j}{2^{j+1}}\le u_0.
\]
For \(\gamma=\alpha\log_2 u_0-\theta\), the phase at \(u_k\) is \(\gamma+k\alpha+\eta_k\) modulo 1, where
\[
|\eta_k|\le \alpha\log_2\frac{u_0}{u_0-H}.
\]
This tends to zero as the starting point tends to infinity, uniformly in the choices of \(f_j\) and \(k\).

The forward irrational rotation by \(\alpha\) is dense on the circle from any starting phase. To see this, the pigeonhole principle gives, for arbitrarily small \(\delta>0\), a positive integer \(q\) with \(0<\|q\alpha\|<\delta\). Follow the multiples of \(q\) through one turn in the direction of the signed step \(q\alpha\pmod1\) of magnitude \(\|q\alpha\|\). These multiples come within \(\delta\) of every phase. By density and compactness, a finite number of the open arcs \((5/8,7/8)-k\alpha\), \(k\ge0\), cover the circle. Thus some \(0\le k\le K\), with \(K\) independent of the initial phase, sends \(\gamma\) into \((5/8,7/8)\). Starting sufficiently far out ensures \(|\eta_k|<1/16\), so this chain member is outside \([0,1/2)\). It follows that no chain of \(K+1\) terms beginning that far out stays in the half-interval class. For the other half-interval class replace \(\theta\) by \(\theta+1/2\). A strictly increasing chain has at most a fixed number of terms below the starting threshold, which gives the uniform bound.

The strict increase is essential to the formulation of the orbit test. Without it, taking \(u_k=f\in F\) for all \(k\) gives a constant chain whenever that class contains \(f\).
