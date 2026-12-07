import Mathlib.Tactic.NormNum.Prime

namespace Submission.Tower.ExplicitPrimeFamily.Block01

def values : List ℕ :=
[  1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447,
  1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579,
  1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723,
  1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861,
  1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017,
  2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179,
  2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341,
  2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521,
  2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683,
  2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803]

theorem length : values.length = 100 := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certified :
    ∀ p ∈ values, p.Prime ∧ p % 3 = 1 := by
  norm_num (config := { maxSteps := 100000 }) [values]

end Submission.Tower.ExplicitPrimeFamily.Block01
