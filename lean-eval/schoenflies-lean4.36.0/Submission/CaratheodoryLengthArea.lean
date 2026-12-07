import Submission.RiemannMapping
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Complex

theorem RiemannHomeomorphData.inverseMap_image {U : Set ℂ}
    (data : RiemannHomeomorphData U) :
    data.inverseMap '' Metric.ball (0 : ℂ) 1 = U := by
  apply Set.Subset.antisymm
  · rintro _ ⟨point, point_mem, rfl⟩
    rw [data.inverseMap_of_mem point_mem]
    exact (data.homeomorph.symm ⟨point, point_mem⟩).property
  · intro point point_mem
    let source : U := ⟨point, point_mem⟩
    let target : Metric.ball (0 : ℂ) 1 := data.homeomorph source
    refine ⟨target, target.property, ?_⟩
    rw [data.inverseMap_of_mem target.property]
    exact congrArg Subtype.val (data.homeomorph.symm_apply_apply source)

theorem RiemannHomeomorphData.inverseMap_injOn {U : Set ℂ}
    (data : RiemannHomeomorphData U) :
    Set.InjOn data.inverseMap (Metric.ball (0 : ℂ) 1) := by
  intro left left_mem right right_mem points_eq
  rw [data.inverseMap_of_mem left_mem, data.inverseMap_of_mem right_mem] at points_eq
  have source_points_eq :
      data.homeomorph.symm ⟨left, left_mem⟩ =
        data.homeomorph.symm ⟨right, right_mem⟩ := Subtype.ext points_eq
  have target_points_eq :
      (⟨left, left_mem⟩ : Metric.ball (0 : ℂ) 1) = ⟨right, right_mem⟩ :=
    data.homeomorph.symm.injective source_points_eq
  exact congrArg Subtype.val target_points_eq

theorem det_complex_smul_one (z : ℂ) :
    |(z • (1 : ℂ →L[ℝ] ℂ)).det| = ‖z‖ ^ 2 := by
  rw [← Complex.restrictScalars_toSpanSingleton]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

theorem RiemannHomeomorphData.inverseMap_deriv_energy {U : Set ℂ}
    (data : RiemannHomeomorphData U) :
    (∫⁻ z in Metric.ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv data.inverseMap z‖ ^ 2) ∂volume) = volume U := by
  let realDerivative : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    (deriv data.inverseMap z) • (1 : ℂ →L[ℝ] ℂ)
  have changeVariables := lintegral_abs_det_fderiv_eq_addHaar_image
    (μ := volume) (f := data.inverseMap) (f' := realDerivative)
    measurableSet_ball
    (fun z hz ↦ ((data.inverseMap_differentiable z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt)
    data.inverseMap_injOn
  rw [data.inverseMap_image] at changeVariables
  calc
    (∫⁻ z in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal (‖deriv data.inverseMap z‖ ^ 2) ∂volume) =
        ∫⁻ z in Metric.ball (0 : ℂ) 1,
          ENNReal.ofReal |(realDerivative z).det| ∂volume := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro z _
      dsimp [realDerivative]
      rw [det_complex_smul_one]
    _ = volume U := changeVariables

end Complex
