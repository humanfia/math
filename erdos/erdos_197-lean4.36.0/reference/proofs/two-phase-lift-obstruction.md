# A shared two-phase lift fails in every two-colouring

**PROVED**

Let the positive orbit \((\{\alpha n\},\{\gamma n\})\) be dense in the two-dimensional torus. For any two-colouring of the positive integers, there are arbitrarily far monochromatic APs that do not lift to vector APs under \(n\mapsto(n,\lfloor\alpha n\rfloor,\lfloor\gamma n\rfloor)\).

## A finite grid

Every two-colouring of \(\{0,1,2,3,4\}^2\) has a monochromatic three-term vector AP with at least one odd step coordinate. Suppose all such APs are mixed. Set the colour of \((2,2)\) to 0 by exchanging colours, and denote the colours of \((1,2)\) and \((2,1)\) by \(u,v\). Exchanging coordinates interchanges \(u,v\), leaving three cases \((0,0),(0,1),(1,1)\). To read the table below, a pair of equal-colour points forces the third point of the indicated AP to the opposite colour. The rows for each case apply in the displayed order.

| Case | Forced point and colour | Progression used |
| --- | --- | --- |
| \(u=0\) | \((3,2)\) and \((0,2)\) both 1 | \((1,2),(2,2),(3,2)\) and \((0,2),(1,2),(2,2)\) |
| \((0,0)\) | \((2,3)\) has 1 | \((2,1),(2,2),(2,3)\) |
| | \((4,1)\) has 0 | \((2,3),(3,2),(4,1)\) |
| | \((3,1)\) has 1 | \((2,1),(3,1),(4,1)\) |
| | \((3,3)\) has 0 | \((3,1),(3,2),(3,3)\) |
| | \((4,4)\) has 1 | \((2,2),(3,3),(4,4)\) |
| \((0,1)\) | \((4,3)\) has 0 | \((2,1),(3,2),(4,3)\) |
| | \((0,1)\) has 1 | \((0,1),(2,2),(4,3)\) |
| | \((1,1)\) has 0 | \((0,1),(1,1),(2,1)\) |
| | \((3,3)\) has 1 | \((1,1),(2,2),(3,3)\) |
| | \((3,4)\) has 0 | \((3,2),(3,3),(3,4)\) |
| | \((2,3)\) has 1 | \((1,2),(2,3),(3,4)\) |
| | \((4,1)\) has 0 | \((2,3),(3,2),(4,1)\) |
| | \((4,2)\) has 1 | \((4,1),(4,2),(4,3)\) |
| | \((2,4)\) has 0 | \((2,4),(3,3),(4,2)\) |
| | \((4,4)\) has 1 | \((2,4),(3,4),(4,4)\) |
| \((1,1)\) | \((3,0)\) has 0 | \((1,2),(2,1),(3,0)\) |
| | \((1,4)\) has 1 | \((1,4),(2,2),(3,0)\) |
| | \((1,3)\) has 0 | \((1,2),(1,3),(1,4)\) |
| | \((3,1)\) has 1 | \((1,3),(2,2),(3,1)\) |
| | \((4,1)\) has 0 | \((2,1),(3,1),(4,1)\) |
| | \((0,3)\) has 1 | \((0,3),(2,2),(4,1)\) |

In the first two cases the AP \((0,2),(2,3),(4,4)\) is all 1. In the last case \((0,3),(1,2),(2,1)\) is all 1. Each listed AP has an odd step coordinate. This proves the grid claim.

## Embedding the grid

Choose positive integers \(a,b\), with \(b>4a\), whose phases are within \(1/128\) on the torus of \((1/2,0)\) and \((0,1/2)\), respectively. Choose arbitrarily large \(N\) whose phase is within \(1/128\) of \((1/4,1/4)\). These choices follow from density, which holds on every tail by translating the dense orbit. Map \((i,j)\) to \(N+ia+jb\). This is injective on the grid. Its phases in coordinate one and two are within \(9/128\) of \(1/4+(i\bmod2)/2\) and \(1/4+(j\bmod2)/2\). These bounds hold for the actual representatives in \([0,1)\) because the target phases are at distance at least \(1/4\) from the ends.

Pull back the colouring of the integers. Apply the grid claim and choose a coordinate in which its monochromatic AP has odd step. The endpoint target phases agree and the middle target differs by \(1/2\). Thus twice the actual middle phase minus the actual endpoint phases is within \(36/128\) of either \(1\) or \(-1\). It is an integer because the map preserves APs. The discrepancy is therefore nonzero, so the lifted floors fail the midpoint identity in that coordinate. This works for arbitrarily large \(N\). \(\square\)
