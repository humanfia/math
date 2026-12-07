import Submission.SphereLinearBubble
import Submission.SphereSingletonGeometry

open scoped Topology unitInterval

noncomputable section

namespace Submission.SphereStraighteningData

open Filter Matrix
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- All quantitative choices needed to straighten one transverse antipode
root to an invertible-matrix bubble. -/
structure Datum
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (model : SphereRegularLocal.LocalModel p t) where
  localDatum : SphereBubble.LocalDatum m
  center_eq : localDatum.center = t
  lower : ℝ
  lower_pos : 0 < lower
  matrix_lower :
    ∀ v : Domain m,
      lower * ‖v‖ ≤ ‖model.derivative.toEuclideanLin v‖
  local_horizontal :
    ∀ u, ‖cubeDomain m u - cubeDomain m t‖ <
        2 * localDatum.scale →
      horizontal m (p u : Target m) =
        model.coordinate (cubeDomain m u)
  local_vertical :
    ∀ u, ‖cubeDomain m u - cubeDomain m t‖ <
        2 * localDatum.scale →
      0 < vertical m (p u)
  taylor :
    ∀ u, ‖cubeDomain m u - cubeDomain m t‖ <
        2 * localDatum.scale →
      ‖model.coordinate (cubeDomain m u) -
          model.derivative.toEuclideanLin
            (cubeDomain m u - cubeDomain m t)‖ ≤
        (lower / 2) *
          ‖cubeDomain m u - cubeDomain m t‖
  farLower : ℝ
  farLower_pos : 0 < farLower
  far_horizontal :
    ∀ u, 2 * localDatum.scale ≤
        ‖cubeDomain m u - cubeDomain m t‖ →
      0 ≤ vertical m (p u) →
        farLower ≤ ‖horizontal m (p u : Target m)‖
  matrixScale : ℝ
  matrixScale_one_le : 1 ≤ matrixScale
  transition_requirement : 2 / lower ≤ matrixScale
  far_requirement : localDatum.scale / farLower ≤ matrixScale
  matrixBoundary :
    ∀ v : Domain m, 1 ≤ ‖v‖ →
      1 ≤
        ‖matrixScale • model.derivative.toEuclideanLin v‖
  matrixClass :
    (Quotient.mk'
        (SphereLinearBubble.scaledMatrixLocalGenLoop
          localDatum model.derivative matrixScale matrixBoundary) :
        HomotopyGroup.Pi (m + 1) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) =
        SphereGenerator.canonicalGeneratorClass m ∨
      (Quotient.mk'
        (SphereLinearBubble.scaledMatrixLocalGenLoop
          localDatum model.derivative matrixScale matrixBoundary) :
        HomotopyGroup.Pi (m + 1) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) =
        (SphereGenerator.canonicalGeneratorClass m)⁻¹

theorem exists_datum
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m))
    (hunique :
      ∀ u, p u = -(SphereGenerator.canonicalBasepoint m) → u = t)
    (model : SphereRegularLocal.LocalModel p t) :
    Nonempty (Datum p t model) := by
  obtain ⟨c, hc, hmatrix⟩ :=
    SphereTaylor.exists_pos_lower_norm_bound
      model.derivative model.det_ne_zero
  have htaylorDerivative :
      HasFDerivAt model.coordinate
        (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ)
          model.derivative)
        (cubeDomain m t) :=
    model.hasFDerivAt
  obtain ⟨rTaylor, hrTaylor, hTaylor⟩ :=
    SphereTaylor.exists_ball_taylor_error_le
      htaylorDerivative (half_pos hc)
  have hverticalRoot : vertical m (p t) = 1 := by
    rw [ht]
    simp [vertical, coe_canonicalBasepoint]
  have hverticalContinuous :
      Continuous
        (fun u : Fin (m + 1) → I =>
          vertical m (p u)) := by
    fun_prop
  have hverticalEventually :
      ∀ᶠ u in 𝓝 t, 0 < vertical m (p u) := by
    have hnhds :
        ∀ᶠ z in 𝓝 (vertical m (p t)), 0 < z := by
      rw [hverticalRoot]
      exact eventually_gt_nhds zero_lt_one
    exact hverticalContinuous.continuousAt.eventually hnhds
  have hlocalEventually :
      ∀ᶠ u in 𝓝 t,
        horizontal m (p u : Target m) =
          model.coordinate (cubeDomain m u) ∧
        0 < vertical m (p u) :=
    model.eventually_horizontal.and hverticalEventually
  obtain ⟨δ, hδ, hlocalBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hlocalEventually
  have hsmall : 0 < min δ rTaylor / 2 :=
    half_pos (lt_min hδ hrTaylor)
  obtain ⟨d, hdcenter, hdsmall⟩ :=
    SphereSingletonGeometry.exists_localDatum_scale_lt
      p t ht hsmall
  have htwoScaleδ : 2 * d.scale < δ := by
    have hdmin : d.scale < min δ rTaylor / 2 := hdsmall
    have hminδ : min δ rTaylor ≤ δ := min_le_left _ _
    linarith
  have htwoScaleTaylor : 2 * d.scale < rTaylor := by
    have hdmin : d.scale < min δ rTaylor / 2 := hdsmall
    have hminr : min δ rTaylor ≤ rTaylor := min_le_right _ _
    linarith
  have hmodelRoot :
      model.coordinate (cubeDomain m t) = 0 := by
    have hlocal := model.eventually_horizontal.self_of_nhds
    change
      horizontal m (p t : Target m) =
        model.coordinate (cubeDomain m t) at hlocal
    rw [ht] at hlocal
    have hhorizontal :
        horizontal m
          (-(SphereGenerator.canonicalBasepoint m : Target m)) = 0 := by
      ext i
      simp [horizontal, coe_canonicalBasepoint]
    exact hlocal.symm.trans hhorizontal
  have hlocalHorizontal :
      ∀ u, ‖cubeDomain m u - cubeDomain m t‖ <
          2 * d.scale →
        horizontal m (p u : Target m) =
          model.coordinate (cubeDomain m u) := by
    intro u hu
    exact (hlocalBall u <| by
      rw [Metric.mem_ball]
      exact
        (SphereSingletonGeometry.dist_le_norm_cubeDomain_sub u t).trans_lt
          (hu.trans htwoScaleδ)).1
  have hlocalVertical :
      ∀ u, ‖cubeDomain m u - cubeDomain m t‖ <
          2 * d.scale →
        0 < vertical m (p u) := by
    intro u hu
    exact (hlocalBall u <| by
      rw [Metric.mem_ball]
      exact
        (SphereSingletonGeometry.dist_le_norm_cubeDomain_sub u t).trans_lt
          (hu.trans htwoScaleδ)).2
  have hlocalTaylor :
      ∀ u, ‖cubeDomain m u - cubeDomain m t‖ <
          2 * d.scale →
        ‖model.coordinate (cubeDomain m u) -
            model.derivative.toEuclideanLin
              (cubeDomain m u - cubeDomain m t)‖ ≤
          (c / 2) * ‖cubeDomain m u - cubeDomain m t‖ := by
    intro u hu
    have hbound :=
      hTaylor (cubeDomain m u) <| by
        rw [dist_eq_norm]
        exact hu.trans htwoScaleTaylor
    have hmap :
        (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ)
            model.derivative)
            (cubeDomain m u - cubeDomain m t) =
          model.derivative.toEuclideanLin
            (cubeDomain m u - cubeDomain m t) := by
      rfl
    rw [hmodelRoot, sub_zero] at hbound
    calc
      ‖model.coordinate (cubeDomain m u) -
          model.derivative.toEuclideanLin
            (cubeDomain m u - cubeDomain m t)‖ =
          ‖model.coordinate (cubeDomain m u) -
            (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ)
              model.derivative)
              (cubeDomain m u - cubeDomain m t)‖ := by
            rw [hmap]
      _ ≤ (c / 2) * ‖cubeDomain m u - cubeDomain m t‖ :=
        hbound
  obtain ⟨μ, hμ, hfar⟩ :=
    SphereSingletonGeometry.exists_pos_horizontal_lower_bound_off_ball
      (r := 2 * d.scale) p t ht hunique
      (mul_pos (by norm_num) d.scale_pos)
  let R : ℝ := max (2 / c) (d.scale / μ)
  obtain ⟨L, hLone, hRL, hLbound, hLclass⟩ :=
    SphereLinearBubble.exists_scaledMatrixLocalGenLoop_classification_ge
      d model.derivative model.det_ne_zero R
  refine ⟨{
    localDatum := d
    center_eq := hdcenter
    lower := c
    lower_pos := hc
    matrix_lower := hmatrix
    local_horizontal := hlocalHorizontal
    local_vertical := hlocalVertical
    taylor := hlocalTaylor
    farLower := μ
    farLower_pos := hμ
    far_horizontal := hfar
    matrixScale := L
    matrixScale_one_le := hLone
    transition_requirement :=
      (le_max_left (2 / c) (d.scale / μ)).trans hRL
    far_requirement :=
      (le_max_right (2 / c) (d.scale / μ)).trans hRL
    matrixBoundary := hLbound
    matrixClass := hLclass
  }⟩

end Submission.SphereStraighteningData
