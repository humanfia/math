# Order tests for anchors at a smaller numerical scale

**PROVED**

Use the rank limit of `anchored-rank-limits.md`, and suppose $a_j$ is a sequence of actual colour-$C$ entries with $a_j/N_j\to0$. Pass to a subsequence on which $\omega_j(a_j)\to\alpha$ and $r_j(a_j)\to\rho$. The limit $\alpha$ is in $G$. For almost every $(x,\xi)$, if the two sites $(x,\xi)$ and $(2x,2\xi-\alpha)$ have colour-$C$ weights summing to more than one, the following rank conditions hold whenever all compared inequalities are strict.

- If the target rank is greater than the source rank, then $\rho$ is at least the source rank.
- If the target rank is smaller than the source rank, then $\rho$ is at most the source rank.

In particular, if an increasing reflected pair has higher source rank than a decreasing reflected pair on positive-measure sets, with weight sums greater than one, then a sequence of small colour-$C$ anchors cannot have phase limit $\alpha$. The two sets can be specified by separated rank bins. For fixed bins and compact source bands, the condition that the sets have positive overlap with weight sum greater than one is open in $\alpha$.

## Transport and rank comparisons

The limiting phase relations hold for the anchors since each character relation in $G$ comes from a frequency in $D$, whose adjusted frequency is eventually zero. On large samples the reflection $n\mapsto 2n-a_j$ has phase limit $2\xi-\alpha$ and real limit $2x$. Its parity is the eventual parity of $a_j$, because the phase coordinate of the character $1/2$ gives the exact parity. The transfer of marginal label measures from `anchored-rank-limits.md` applies with these parameters. Indeed pushing a weak reflected-label measure to the target coordinates gives the limit of the label restricted to that parity. The affine phase map to the parity coset is injective and sends Haar measure to normalized Haar measure on it. The real map tends to doubling, so the original reflected-label measure is the prescribed target label density evaluated at $(2x,2\xi-\alpha)$. These claims hold on compact positive bands and all limits use boundary-null real intervals.

Take a common weak limit of the joint labels at $n$ and $2n-a_j$ for all dyadic bins after passing to a diagonal subsequence. The distribution construction and the marginals are as in `anchored-rank-limits.md`. Where the conditional weight sum for colour $C$ exceeds one, the joint probability of both sites having colour $C$ is positive. A further restriction to separated bins detects any strict source-to-target rank comparison and any strict comparison of $\rho$ with the source rank. On an increasing pair, if $\rho$ is strictly below the source rank, that triple of actual ranks would be increasing for large $j$. On a decreasing pair, if $\rho$ is strictly above the source rank, it would be decreasing. Here the source $n$ exceeds $a_j$ and the target exceeds $n$ on every fixed compact positive band for large $j$. Both contradictions imply the asserted conditions, by the countable bin tests. The impossibility for two source bins follows by taking one with every source rank strictly above the other, so no $\rho$ satisfies the conditions.

## Openness of the test

For fixed bins and real bands let $F(x,\xi)$ and $J(2x,\eta)$ be the two label densities in the tested colour, extended by zero off the respective bands. The integral
\[
\int \big[F(x,\xi)+J(2x,2\xi-\alpha)-1\big]_+\,dx\,d\xi
\]
is positive exactly when the two specified bins have the required weight sum on a set of positive measure. It is continuous in $\alpha$ by the Lipschitz bound for the positive part and translation continuity of $J$ in $L^1$. In the integral of the difference, the affine doubling map has bounded density with respect to Haar measure. Positivity for each of two separated tests is therefore open. $\square$
