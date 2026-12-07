import ChallengeDeps

namespace Submission.CrossingArithmetic

/-- The numerical core of the crossing lemma at the optimizing sampling
probability `p = 2Av/e`. -/
lemma cubic_of_chosen_sampling_inequality
    {v e x A : ℝ}
    (hv : 0 < v) (hA : 0 < A) (_hx : 0 ≤ x)
    (hlarge : 2 * A * v < e)
    (hsample :
      (2 * A * v / e) ^ 2 * e ≤
        A * (2 * A * v / e) * v +
          (2 * A * v / e) ^ 4 * x) :
    e ^ 3 ≤ 8 * A ^ 2 * v ^ 2 * x := by
  have he : 0 < e := lt_trans (by positivity : 0 < 2 * A * v) hlarge
  let p : ℝ := 2 * A * v / e
  have hs : p ^ 2 * e ≤ A * p * v + p ^ 4 * x := by
    simpa [p] using hsample
  have hs' :=
    mul_le_mul_of_nonneg_right hs (pow_nonneg he.le 4)
  dsimp [p] at hs'
  have he0 : e ≠ 0 := ne_of_gt he
  field_simp [he0] at hs'
  ring_nf at hs'
  nlinarith

/-- The numerical core of the crossing lemma.  The hypothesis is precisely
the inequality obtained by independently retaining every vertex with
probability `p`: vertices, edges, and proper crossings survive with
probabilities `p`, `p²`, and `p⁴`, respectively. -/
lemma cubic_of_sampling_inequality
    {v e x A : ℝ}
    (hv : 0 < v) (hA : 0 < A) (hx : 0 ≤ x)
    (hlarge : 2 * A * v < e)
    (hsample : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p ^ 2 * e ≤ A * p * v + p ^ 4 * x) :
    e ^ 3 ≤ 8 * A ^ 2 * v ^ 2 * x := by
  have hnum : 0 ≤ 2 * A * v := by positivity
  have he : 0 < e := lt_trans (by positivity : 0 < 2 * A * v) hlarge
  apply cubic_of_chosen_sampling_inequality hv hA hx hlarge
  exact hsample _ (div_nonneg hnum he.le) ((div_le_one he).2 hlarge.le)

/-- If the number of crossings is itself at most quadratic in the number of
vertices, the sampling estimate becomes a quartic incidence bound. -/
lemma cubic_of_sampling_and_quadratic_crossings
    {v e x A B : ℝ}
    (hv : 0 < v) (hA : 0 < A) (_hB : 0 ≤ B) (hx : 0 ≤ x)
    (hlarge : 2 * A * v < e)
    (hsample : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p ^ 2 * e ≤ A * p * v + p ^ 4 * x)
    (hcross : x ≤ B * v ^ 2) :
    e ^ 3 ≤ 8 * A ^ 2 * B * v ^ 4 := by
  calc
    e ^ 3 ≤ 8 * A ^ 2 * v ^ 2 * x :=
      cubic_of_sampling_inequality hv hA hx hlarge hsample
    _ ≤ 8 * A ^ 2 * v ^ 2 * (B * v ^ 2) := by
      gcongr
    _ = 8 * A ^ 2 * B * v ^ 4 := by ring

end Submission.CrossingArithmetic
