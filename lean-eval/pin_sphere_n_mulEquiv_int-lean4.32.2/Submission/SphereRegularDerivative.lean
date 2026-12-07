import Submission.SphereTaylor
import Submission.SphereRegularApprox

open scoped ContDiff Topology unitInterval

noncomputable section

namespace Submission.SphereRegularDerivative

open Filter
open Submission.SphereRegularApprox

variable {m : ℕ}
variable {q : GenLoop (Fin (m + 1)) (UnitSphere m)
  (SphereGenerator.canonicalBasepoint m)}

/-- The horizontal coordinate of the normalized raw map used in the
regularization construction.  Unlike the sphere-valued map, this is defined
on the whole ambient Euclidean domain. -/
def normalizedHorizontal
    (a : SmoothSphereApprox.Approximation q) (y : Domain m)
    (v : Domain m) : Domain m :=
  horizontal m <|
    NormedSpace.normalize (transformedRaw a y v)

@[fun_prop]
theorem contDiff_normalizedHorizontal
    (a : SmoothSphereApprox.Approximation q) (y : Domain m)
    (hy : ‖y‖ < 1 / 2) :
    ContDiff ℝ ∞ (normalizedHorizontal a y) := by
  have hraw : ContDiff ℝ ∞ (transformedRaw a y) :=
    contDiff_transformedRaw a y
  have hnormalized :
      ContDiff ℝ ∞
        (fun v : Domain m =>
          NormedSpace.normalize (transformedRaw a y v)) := by
    change ContDiff ℝ ∞
      (fun v : Domain m =>
        ‖transformedRaw a y v‖⁻¹ • transformedRaw a y v)
    exact
      ((hraw.norm ℝ (transformedRaw_ne_zero a hy)).inv fun v =>
        norm_ne_zero_iff.mpr (transformedRaw_ne_zero a hy v)).smul hraw
  exact (contDiff_horizontal m).comp hnormalized

@[simp]
theorem normalizedHorizontal_cubeDomain
    (a : SmoothSphereApprox.Approximation q) (y : Domain m)
    (hy : ‖y‖ < 1 / 2) (t : Fin (m + 1) → I) :
    normalizedHorizontal a y (cubeDomain m t) =
      horizontal m (regularizedGenLoop a y hy t : Target m) :=
  rfl

theorem vertical_normalizedRaw_gt_half_of_regularizedMap_eq_antipode
    (a : SmoothSphereApprox.Approximation q) {y : Domain m}
    (hy : ‖y‖ < 1 / 2) (t : Fin (m + 1) → I)
    (ht :
      regularizedGenLoop a y hy t =
        -(SphereGenerator.canonicalBasepoint m)) :
    1 / 2 < vertical m (normalizedRaw a (cubeDomain m t)) := by
  let v := cubeDomain m t
  let u := normalizedRaw a v
  let w := transformedRaw a y v
  have hwne : w ≠ 0 := transformedRaw_ne_zero a hy v
  have hnormalize :
      NormedSpace.normalize w =
        -(SphereGenerator.canonicalBasepoint m : Target m) := by
    have hvalue := congrArg Subtype.val ht
    change
      NormedSpace.normalize
          (transformedRaw a y (cubeDomain m t)) =
        -(SphereGenerator.canonicalBasepoint m : Target m) at hvalue
    simpa only [w, v] using hvalue
  have hw :
      w = ‖w‖ •
        (-(SphereGenerator.canonicalBasepoint m : Target m)) := by
    calc
      w = ‖w‖ • NormedSpace.normalize w :=
        (NormedSpace.norm_smul_normalize w).symm
      _ = ‖w‖ •
          (-(SphereGenerator.canonicalBasepoint m : Target m)) := by
        rw [hnormalize]
  have hnormpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hwlast : vertical m w = ‖w‖ := by
    calc
      vertical m w =
          vertical m
            (‖w‖ •
              (-(SphereGenerator.canonicalBasepoint m : Target m))) :=
        congrArg (vertical m) hw
      _ = ‖w‖ := by
        simp [vertical, coe_canonicalBasepoint]
  have hcoord := transformedRaw_last a y v
  change vertical m w = 2 * vertical m u - 1 at hcoord
  rw [hwlast] at hcoord
  linarith

theorem normalizedHorizontal_eq_near_antipode
    (a : SmoothSphereApprox.Approximation q) {y : Domain m}
    (hy : ‖y‖ < 1 / 2) (t : Fin (m + 1) → I)
    (ht :
      regularizedGenLoop a y hy t =
        -(SphereGenerator.canonicalBasepoint m)) :
    normalizedHorizontal a y =ᶠ[𝓝 (cubeDomain m t)]
      fun v =>
        ‖transformedRaw a y v‖⁻¹ •
          (horizontalMap a v - y) := by
  have hvertical :
      1 / 2 <
        vertical m (normalizedRaw a (cubeDomain m t)) :=
    vertical_normalizedRaw_gt_half_of_regularizedMap_eq_antipode
      a hy t ht
  have hcontinuous :
      Continuous
        (fun v : Domain m =>
          vertical m (normalizedRaw a v)) := by
    fun_prop
  filter_upwards [
    hcontinuous.continuousAt.eventually
      (eventually_gt_nhds hvertical)] with v hv
  have hcutoff :
      Real.smoothTransition
          (2 * vertical m (normalizedRaw a v)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  ext i
  change
    ‖transformedRaw a y v‖⁻¹ *
        transformedRaw a y v i.castSucc =
      ‖transformedRaw a y v‖⁻¹ *
        (horizontalMap a v i - y i)
  rw [transformedRaw_castSucc, hcutoff]
  simp only [one_mul, horizontalMap]

/-- At a transverse antipode root, normalization merely multiplies the
horizontal derivative by a positive scalar. -/
theorem hasFDerivAt_normalizedHorizontal_at_antipode
    (a : SmoothSphereApprox.Approximation q) {y : Domain m}
    (hy : ‖y‖ < 1 / 2) (t : Fin (m + 1) → I)
    (ht :
      regularizedGenLoop a y hy t =
        -(SphereGenerator.canonicalBasepoint m)) :
    HasFDerivAt (normalizedHorizontal a y)
      (‖transformedRaw a y (cubeDomain m t)‖⁻¹ •
        fderiv ℝ (horizontalMap a) (cubeDomain m t))
      (cubeDomain m t) := by
  let x := cubeDomain m t
  let c : Domain m → ℝ :=
    fun v => ‖transformedRaw a y v‖⁻¹
  let g : Domain m → Domain m :=
    fun v => horizontalMap a v - y
  have hc : DifferentiableAt ℝ c x := by
    have hraw : ContDiff ℝ ∞ (transformedRaw a y) :=
      contDiff_transformedRaw a y
    have hcontDiff : ContDiff ℝ ∞ c := by
      dsimp only [c]
      exact
        (hraw.norm ℝ (transformedRaw_ne_zero a hy)).inv fun v =>
          norm_ne_zero_iff.mpr (transformedRaw_ne_zero a hy v)
    exact (hcontDiff.differentiable (by simp)).differentiableAt
  have hg : HasFDerivAt g
      (fderiv ℝ (horizontalMap a) x) x := by
    have hdifferentiable :
        DifferentiableAt ℝ (horizontalMap a) x :=
      ((contDiff_horizontalMap a).differentiable (by norm_num)).differentiableAt
    exact hdifferentiable.hasFDerivAt.sub_const y
  have hgzero : g x = 0 := by
    dsimp only [g, x]
    rw [horizontalMap_eq_of_regularizedMap_eq_antipode a hy t ht]
    exact sub_self y
  have hproduct :
      HasFDerivAt (c • g)
        (c x • fderiv ℝ (horizontalMap a) x) x := by
    have hzero :
        (fderiv ℝ c x).smulRight (g x) = 0 := by
      rw [hgzero]
      exact ContinuousLinearMap.smulRight_zero _
    simpa only [hzero, add_zero] using hc.hasFDerivAt.smul hg
  apply hproduct.congr_of_eventuallyEq
  filter_upwards [
    normalizedHorizontal_eq_near_antipode a hy t ht] with v hv
  change normalizedHorizontal a y v = c v • g v
  simpa only [c, g] using hv

theorem det_fderiv_normalizedHorizontal_ne_zero
    (a : SmoothSphereApprox.Approximation q) {y : Domain m}
    (hy : ‖y‖ < 1 / 2)
    (hregular : ∀ v, horizontalMap a v = y →
      (fderiv ℝ (horizontalMap a) v).det ≠ 0)
    (t : Fin (m + 1) → I)
    (ht :
      regularizedGenLoop a y hy t =
        -(SphereGenerator.canonicalBasepoint m)) :
    (fderiv ℝ (normalizedHorizontal a y)
      (cubeDomain m t)).det ≠ 0 := by
  have hderiv :=
    hasFDerivAt_normalizedHorizontal_at_antipode a hy t ht
  rw [hderiv.fderiv]
  change
    LinearMap.det
        ((↑(‖transformedRaw a y (cubeDomain m t)‖⁻¹ •
          fderiv ℝ (horizontalMap a) (cubeDomain m t)) :
            Domain m →ₗ[ℝ] Domain m)) ≠ 0
  rw [show
      (↑(‖transformedRaw a y (cubeDomain m t)‖⁻¹ •
          fderiv ℝ (horizontalMap a) (cubeDomain m t)) :
        Domain m →ₗ[ℝ] Domain m) =
        ‖transformedRaw a y (cubeDomain m t)‖⁻¹ •
          (↑(fderiv ℝ (horizontalMap a) (cubeDomain m t)) :
            Domain m →ₗ[ℝ] Domain m) by
      rfl]
  rw [LinearMap.det_smul]
  apply mul_ne_zero
  · exact pow_ne_zero _
      (inv_ne_zero (norm_ne_zero_iff.mpr
        (transformedRaw_ne_zero a hy (cubeDomain m t))))
  · exact hregular _
      (horizontalMap_eq_of_regularizedMap_eq_antipode a hy t ht)

end Submission.SphereRegularDerivative
