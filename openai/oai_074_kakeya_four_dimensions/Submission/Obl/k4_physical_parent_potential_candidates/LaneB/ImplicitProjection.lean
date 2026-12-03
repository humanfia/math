import Submission.Obl.k4_physical_parent_potential_candidates.FubiniImplicit

namespace Submission.Obl.k4_physical_parent_potential_candidates

open Set FubiniJets

noncomputable section

namespace FubiniHessian

/-- The implicit cubic projection holds before the regular Hessian patch
has been selected. No inverse Hessian occurs in the cleared identity. -/
theorem implicit_cleared_identity
    {f b c Pot : FubiniBase → ℝ} {U : Set FubiniBase} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 6 f U) (hb : ContDiffOn ℝ 3 b U) (hc : ContDiffOn ℝ 3 c U)
    (a : ℝ) (heq : ∀ y ∈ U, Pot y = a*(f y*f y)+b y*f y+c y)
    {x : FubiniBase} (hx : x ∈ U)
    (hB2 : ∀ i j, jet b 2 ![i,j] x = 0)
    (hB3 : ∀ i j k, jet b 3 ![i,j,k] x = 0)
    (hC3 : ∀ i j k, jet c 3 ![i,j,k] x = 0)
    (i j k : Fin 3) :
    ConicTensor.cleared (hessian f x) (cubic Pot x) i j k =
      (2*a*f x+b x)*clearedCubicError f x i j k := by
  apply ConicTensor.cleared_of_implicit_identity (hessian f x)
    (hessian_symmetric hU hf hx) (cubic f x) (cubic Pot x)
    (fun l => 2*a*jet f 1 ![l] x+jet b 1 ![l] x)
    (2*a*f x+b x)
  intro l m n
  exact implicit_cubic_identity hU (hf.of_le (by norm_num)) hb hc a heq hx hB2 hB3 hC3 l m n

/-- A lower bound on the hidden derivative suffices to recover the graph
cleared error from its potential projection, including at singular Hessians. -/
theorem graph_cleared_bound_of_implicit
    {f b c Pot : FubiniBase → ℝ} {U : Set FubiniBase} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 6 f U) (hb : ContDiffOn ℝ 3 b U) (hc : ContDiffOn ℝ 3 c U)
    (a : ℝ) (heq : ∀ y ∈ U, Pot y = a*(f y*f y)+b y*f y+c y)
    {x : FubiniBase} (hx : x ∈ U)
    (hB2 : ∀ i j, jet b 2 ![i,j] x = 0)
    (hB3 : ∀ i j k, jet b 3 ![i,j,k] x = 0)
    (hC3 : ∀ i j k, jet c 3 ![i,j,k] x = 0)
    {s K ε : ℝ} (hs : 0 < s) (hK : 0 < K)
    (hlower : s/K ≤ |2*a*f x+b x|)
    (hsmall : ∀ i j k, |ConicTensor.cleared (hessian f x) (cubic Pot x) i j k| ≤ ε)
    (i j k : Fin 3) : |clearedCubicError f x i j k| ≤ K*ε/s := by
  have hh := hsmall i j k
  rw [implicit_cleared_identity hU hf hb hc a heq hx hB2 hB3 hC3, abs_mul] at hh
  have hm := mul_le_mul_of_nonneg_right hlower (abs_nonneg (clearedCubicError f x i j k))
  apply (le_div_iff₀ hs).2
  have he : |clearedCubicError f x i j k| *s =
      K*((s/K)*|clearedCubicError f x i j k|) := by field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (hm.trans hh) hK.le

end FubiniHessian

end

end Submission.Obl.k4_physical_parent_potential_candidates
