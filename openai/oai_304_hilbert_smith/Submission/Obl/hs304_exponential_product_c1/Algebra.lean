import Mathlib

namespace Submission.Obl.hs304_exponential_product_c1

/-- Move all copies of a fixed factor to the right of a subdivided product. -/
lemma pow_mul_inv_eq_prod_conjugates {G : Type*} [Group G] (a b : G) (n : ℕ) :
    (b * a) ^ n * (a ^ n)⁻¹ =
      ((List.range n).map (fun j => a ^ j * b * (a ^ j)⁻¹)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← ih, pow_succ (b * a), pow_succ a]
    group

end Submission.Obl.hs304_exponential_product_c1
