# Bounded lag is impossible in a two-colour solution

**PROVED**

There is no partition of $\mathbb N$ into two AP-free enumerations for which a fixed finite $K\ge1$ bounds $m/n$ whenever $m$ precedes $n$ of the same colour. The same conclusion holds if the bound is required only when $n$ is sufficiently large.

## Proof

Apply `measurable-rank-limit.md` to the putative orders. Its proof of the strict rank comparison for $y>Kx$ also works for the eventual bound. Each compact real interval used to test this comparison scales to integers above the eventual threshold for all sufficiently large scales.

Fix a phase where both rank-limit conclusions hold. Each of the two measurable real colour classes has a rank satisfying the strict monotone avoidance of `atomic-measurable-ranks.md`. Consequently up to null sets it is partitioned into countably many positive-measure rank levels. Each such level $P$ is reflection-closed in its colour almost everywhere by the rank-limit conclusion about adjacent ties.

Write $a$ and $b$ for the essential infimum and supremum of $P$. Its positive measure in the positive reals implies $a<\infty$ and $b>0$. If $b>Ka$, take positive-measure parts of $P$ in two separated bounded intervals with every value in the second exceeding $K$ times every value in the first. Their product has positive measure. The strict lag comparison requires the rank in the second interval to exceed that in the first, contradicting their common rank. Hence $b\le Ka$ and $0<a\le b<\infty$. Choosing arbitrary labels on any remaining null set does not change the reflection condition.

This gives countably many measurable stages of multiplicative extent at most $K$ in a two-colouring of the positive reals. The obstruction in `reflection-closed-measurable-stages.md` rules it out. $\square$
