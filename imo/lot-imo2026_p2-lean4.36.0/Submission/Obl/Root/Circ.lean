import Mathlib
import ChallengeDeps

namespace Submission.Obl.Root

set_option maxHeartbeats 1000000

/-- Circumcentre step in real coordinates: if `O = (o1,o2)` is equidistant from
`(0,0)`, `K = (k1,k2)`, `L = (l1,l2)`, the points `0,K,L` are not collinear and the
explicit quantity `D` vanishes, then `O` is equidistant from `(1/2,0)` and
`(tr/2,ti/2)`. -/
lemma circ_real (k1 k2 l1 l2 o1 o2 tr ti : ℝ)
    (hδ : k1 * l2 - k2 * l1 ≠ 0)
    (hO1 : o1 ^ 2 + o2 ^ 2 = (o1 - k1) ^ 2 + (o2 - k2) ^ 2)
    (hO2 : o1 ^ 2 + o2 ^ 2 = (o1 - l1) ^ 2 + (o2 - l2) ^ 2)
    (hD : ((tr ^ 2 + ti ^ 2 - 1) / 2) * (k1 * l2 - k2 * l1)
        - (l1 ^ 2 + l2 ^ 2) * (k1 * ti - k2 * (tr - 1))
        + (k1 ^ 2 + k2 ^ 2) * (l1 * ti - l2 * (tr - 1)) = 0) :
    (o1 - 1/2) ^ 2 + o2 ^ 2 = (o1 - tr/2) ^ 2 + (o2 - ti/2) ^ 2 := by
  have h1 : 2 * (o1 * k1 + o2 * k2) = k1 ^ 2 + k2 ^ 2 := by linarith
  have h2 : 2 * (o1 * l1 + o2 * l2) = l1 ^ 2 + l2 ^ 2 := by linarith
  set Dp : ℝ := k1 * l2 - k2 * l1 with hDp
  set A : ℝ := (tr - 1) * l2 - ti * l1 with hA
  set B : ℝ := k1 * ti - k2 * (tr - 1) with hB
  have hα : A * k1 + B * l1 = (tr - 1) * Dp := by
    rw [hA, hB, hDp]; ring
  have hβ : A * k2 + B * l2 = ti * Dp := by
    rw [hA, hB, hDp]; ring
  have e1 : o1 * (tr - 1) + o2 * ti =
      (o1 * (A * k1 + B * l1) + o2 * (A * k2 + B * l2)) / Dp := by
    rw [hα, hβ]
    field_simp [hδ]
  have e2 : o1 * (A * k1 + B * l1) + o2 * (A * k2 + B * l2) =
      (A * (k1 ^ 2 + k2 ^ 2) + B * (l1 ^ 2 + l2 ^ 2)) / 2 := by
    linear_combination (A / 2) * h1 + (B / 2) * h2
  have key : o1 * (tr - 1) + o2 * ti =
      (A * (k1 ^ 2 + k2 ^ 2) + B * (l1 ^ 2 + l2 ^ 2)) / (2 * Dp) := by
    rw [e1, e2]
    field_simp
    try ring
  have hnum : A * (k1 ^ 2 + k2 ^ 2) + B * (l1 ^ 2 + l2 ^ 2) =
      ((tr ^ 2 + ti ^ 2 - 1) / 2) * Dp := by
    rw [hA, hB, hDp] at *
    linarith
  have hfin : o1 * (tr - 1) + o2 * ti = (tr ^ 2 + ti ^ 2 - 1) / 4 := by
    rw [key, hnum]
    field_simp [hδ]
    try ring
  have hred : (o1 - 1/2) ^ 2 + o2 ^ 2 - ((o1 - tr/2) ^ 2 + (o2 - ti/2) ^ 2) =
      o1 * (tr - 1) + o2 * ti - (tr ^ 2 + ti ^ 2 - 1) / 4 := by ring
  linarith [hfin, hred]

end Submission.Obl.Root
