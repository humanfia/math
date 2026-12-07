import Submission.P2M.Context_c0cd50f2789a4f26970ca03d10d79488
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip
                                                               
                                                        

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

namespace Geometry.Equichordal

private theorem complexSquaredRadius_complexify (O p : Plane) :
    complexSquaredRadius O (complexifyPoint p) =
      ((‖p - O‖ : ℝ) : ℂ) ^ 2 := by
  calc
    complexSquaredRadius O (complexifyPoint p) =
        Complex.ofReal (((p - O) 0) ^ 2 + ((p - O) 1) ^ 2) := by
      dsimp only [complexSquaredRadius, complexifyPoint,
        Prod.fst, Prod.snd]
      simp only [PiLp.sub_apply]
      push_cast
      ring
    _ = Complex.ofReal (∑ i, ((p - O) i) ^ 2) := by
      rw [Fin.sum_univ_two]
    _ = Complex.ofReal (‖p - O‖ ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq]
    _ = ((‖p - O‖ : ℝ) : ℂ) ^ 2 := by
      push_cast
      rfl

private theorem complex_sqrt_real_sq_of_pos {r : ℝ} (hr : 0 < r) :
    Complex.sqrt (((r : ℂ) ^ 2)) = (r : ℂ) := by
  rw [Complex.sqrt]
  exact Complex.sq_cpow_two_inv (by exact_mod_cast hr)

private theorem complex_sq_mem_slitPlane_of_re_pos {x : ℂ}
    (hx : 0 < x.re) : x ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : x.im = 0
  · left
    simp only [pow_two, Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_pos hx hx
  · right
    simp only [pow_two, Complex.mul_im]
    intro h
    apply him
    have hprod : (2 * x.re) * x.im = 0 := by nlinarith only [h]
    exact (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (by norm_num) (ne_of_gt hx))

private theorem complexify_mem_complexEndpointFlipDomain
    {O p : Plane} (hp : p ∈ flipDomain O) :
    complexifyPoint p ∈ complexEndpointFlipDomain O := by
  let r : ℝ := ‖p - O‖
  have hr0 : 0 < r := hp.1
  have hr1 : r < 1 := hp.2
  have hq := complexSquaredRadius_complexify O p
  have hsqrt : Complex.sqrt
      (complexSquaredRadius O (complexifyPoint p)) = (r : ℂ) := by
    rw [hq]
    exact complex_sqrt_real_sq_of_pos hr0
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]
    exact complex_sq_mem_slitPlane_of_re_pos (by exact_mod_cast hr0)
  · rw [hsqrt]
    exact hr0
  · rw [hsqrt]
    exact hr1

private theorem complexEndpointFlip_real_agrees
    {O p : Plane} (hp : p ∈ flipDomain O) :
    complexEndpointFlip O (complexifyPoint p) =
      complexifyPoint (endpointFlip O p) := by
  let r : ℝ := ‖p - O‖
  have hr0 : 0 < r := hp.1
  have hq := complexSquaredRadius_complexify O p
  have hsqrt : Complex.sqrt
      (complexSquaredRadius O (complexifyPoint p)) = (r : ℂ) := by
    rw [hq]
    exact complex_sqrt_real_sq_of_pos hr0
  unfold complexEndpointFlip
  rw [hsqrt]
  unfold endpointFlip
  apply Prod.ext
  · change (p 0 : ℂ) - (r : ℂ)⁻¹ * ((p 0 : ℂ) - (O 0 : ℂ)) =
      ((p 0 - r⁻¹ * (p 0 - O 0) : ℝ) : ℂ)
    push_cast
    rfl
  · change (p 1 : ℂ) - (r : ℂ)⁻¹ * ((p 1 : ℂ) - (O 1 : ℂ)) =
      ((p 1 - r⁻¹ * (p 1 - O 1) : ℝ) : ℂ)
    push_cast
    rfl

end Geometry.Equichordal

theorem _root_.P2M_Sol_e29b741a790e477e8bd1a4c1dd3b3eed.solution {O p : Plane} (hp : p ∈ flipDomain O) :
    complexifyPoint p ∈ complexEndpointFlipDomain O ∧
      complexEndpointFlip O (complexifyPoint p) = complexifyPoint (endpointFlip O p) := by
  exact ⟨complexify_mem_complexEndpointFlipDomain hp, complexEndpointFlip_real_agrees hp⟩

