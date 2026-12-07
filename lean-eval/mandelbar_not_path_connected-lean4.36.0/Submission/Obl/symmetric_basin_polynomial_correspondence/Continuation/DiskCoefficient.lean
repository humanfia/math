import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SecondDerivatives

open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- The first two derivatives of the squared inverse relation determine
its first nonconstant coefficient. -/
theorem coefficient_of_squared_inverse {u h : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hh : AnalyticAt ℂ h 0) (hu0 : u 0 = 1)
    (he : (fun w => u (w ^ 2) * (1 + w * h w) ^ 2) =ᶠ[𝓝 0] fun _ => 1) :
    deriv u 0 = -2 * deriv h 0 := by
  let A : ℂ → ℂ := fun w => u (w ^ 2)
  let V : ℂ → ℂ := fun w => 1 + w * h w
  have hA : AnalyticAt ℂ A 0 := by
    have hup : AnalyticAt ℂ u ((0 : ℂ) ^ 2) := by simpa using hu
    exact hup.comp (f := fun w : ℂ => w ^ 2) (analyticAt_id.pow 2)
  have hV : AnalyticAt ℂ V 0 := analyticAt_const.add (analyticAt_id.mul hh)
  have hA0 : A 0 = 1 := by simp [A, hu0]
  have hV0 : V 0 = 1 := by simp [V]
  have hdA : deriv A 0 = 0 := by
    change deriv (u ∘ (fun w : ℂ => w ^ 2)) 0 = 0
    rw [deriv_comp (0 : ℂ) (h := fun w : ℂ => w ^ 2)
      (by simpa using hu.differentiableAt)
      ((differentiableAt_id.pow 2)), deriv_pow_field]
    simp
  have hdV : deriv V 0 = h 0 := by
    dsimp only [V]
    rw [deriv_const_add, deriv_fun_mul (c := fun w : ℂ => w) differentiableAt_id hh.differentiableAt]
    simp
  have hddA : deriv (deriv A) 0 = 2 * deriv u 0 := second_deriv_comp_sq_zero hu
  have hddV : deriv (deriv V) 0 = 2 * deriv h 0 := by
    dsimp only [V]
    rw [second_deriv_add (f := fun _ : ℂ => 1) (g := fun w : ℂ => w * h w)
      analyticAt_const (analyticAt_id.mul hh)]
    rw [show deriv (fun _ : ℂ => (1 : ℂ)) = (fun _ => 0) by funext z; exact deriv_const z 1,
      deriv_const, zero_add, second_deriv_id_mul_zero hh]
  have he' : (fun w => A w * (V w * V w)) =ᶠ[𝓝 0] fun _ => 1 := by
    simpa only [A, V, pow_two] using he
  have hd : deriv (fun w => A w * (V w * V w)) 0 = 0 := by
    rw [he'.deriv_eq, deriv_const]
  rw [deriv_fun_mul (d := fun w => V w * V w) hA.differentiableAt (hV.mul hV).differentiableAt,
    deriv_fun_mul hV.differentiableAt hV.differentiableAt, hA0, hV0, hdA, hdV] at hd
  have hh0 : h 0 = 0 := by linear_combination hd / 2
  have hdd : deriv (deriv (fun w => A w * (V w * V w))) 0 = 0 := by
    rw [he'.deriv.deriv_eq]
    simp only [show deriv (fun _ : ℂ => (1 : ℂ)) = (fun _ => 0) by
      funext z; exact deriv_const z 1, deriv_const]
  rw [second_deriv_mul (g := fun w => V w * V w) hA (hV.mul hV), second_deriv_mul hV hV,
    hA0, hV0, hdA, hdV, hddA, hddV, hh0] at hdd
  linear_combination hdd / 2

/-- The square-root transform and its exterior inverse satisfy the
coefficient identity needed to transfer the area estimate to class S. -/
theorem classS_inverse_root_coefficient {f g h : ℂ → ℂ}
    (hf : f ∈ LeanPool.LeanComplexAnalysis.classS)
    (hg : g ∈ LeanPool.LeanComplexAnalysis.classS)
    (hroot : ∀ w ∈ ball (0 : ℂ) 1, g w ^ 2 = f (w ^ 2))
    (hh : AnalyticOnNhd ℂ h (ball 0 1))
    (he : ∀ z, 1 < ‖z‖ → (g z⁻¹)⁻¹ = z + h z⁻¹) :
    deriv (deriv f) 0 = -4 * deriv h 0 := by
  let u := dslope f 0
  have hf' : AnalyticOnNhd ℂ f (ball 0 1) :=
    hf.1.differentiableOn.analyticOnNhd isOpen_ball
  have hu : AnalyticAt ℂ u 0 :=
    ((LeanPool.LeanComplexAnalysis.analyticOn_dslope_of_analyticOn f hf.1).differentiableOn.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)
  have hu0 : u 0 = 1 := by simpa only [u, dslope_same] using hf.2.2.2
  have hid (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      u (w ^ 2) * (1 + w * h w) ^ 2 = 1 := by
    by_cases hw0 : w = 0
    · simp [hw0, hu0]
    have hgw0 : g w ≠ 0 := by
      intro hgw
      apply hw0
      exact hg.2.1 hw (mem_ball_self one_pos) (hgw.trans hg.2.2.1.symm)
    have hwi : 1 < ‖w⁻¹‖ := by
      rw [norm_inv]
      apply (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr
      simpa only [mem_ball, dist_zero_right] using hw
    have hi := he w⁻¹ hwi
    simp only [inv_inv] at hi
    have hprod : g w * (1 + w * h w) = w := by
      field_simp [hw0, hgw0] at hi
      exact hi.symm
    have huval : w ^ 2 * u (w ^ 2) = f (w ^ 2) := by
      simpa only [u, sub_zero, smul_eq_mul, hf.2.2.1] using sub_smul_dslope f 0 (w ^ 2)
    apply mul_left_cancel₀ (pow_ne_zero 2 hw0)
    calc
      w ^ 2 * (u (w ^ 2) * (1 + w * h w) ^ 2) =
          f (w ^ 2) * (1 + w * h w) ^ 2 := by rw [← mul_assoc, huval]
      _ = (g w * (1 + w * h w)) ^ 2 := by rw [← hroot w hw, mul_pow]
      _ = w ^ 2 * 1 := by rw [hprod, mul_one]
  have hcoef := coefficient_of_squared_inverse hu (hh 0 (mem_ball_self one_pos)) hu0
    (Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) one_pos) hid)
  rw [second_deriv_eq_two_mul_dslope hf' hf.2.2.1]
  change 2 * deriv u 0 = _
  rw [hcoef]
  ring

/-- A uniform second-derivative bound for normalized injective disk maps.
Its coarse constant is sufficient for distortion and normal-family bounds. -/
theorem classS_second_derivative_bound {f : ℂ → ℂ}
    (hf : f ∈ LeanPool.LeanComplexAnalysis.classS) : ‖deriv (deriv f) 0‖ ≤ 80 := by
  obtain ⟨g, hg, hroot⟩ := LeanPool.LeanComplexAnalysis.square_root_transform_in_S f hf
  obtain ⟨h, hh, he, hb⟩ := classSigma_coefficient_bound
    (LeanPool.LeanComplexAnalysis.inv_f_inv_in_Sigma g hg)
  simp only [one_div] at he
  rw [classS_inverse_root_coefficient hf hg hroot hh he, norm_mul]
  norm_num
  linarith

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
