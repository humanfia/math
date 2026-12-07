import Submission.CaratheodoryArcBoundary
import Submission.CaratheodorySelectedRadiusRoutes

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

structure NormalizedInverseArcBoundaryParameters
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) where
  left : UnitSphere
  right : UnitSphere
  left_eval :
    r left = planeComplexHomeomorph.symm
      (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ)
  right_eval :
    r right = planeComplexHomeomorph.symm
      (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ)
  left_ne_right : left ≠ right

noncomputable def normalizedInverseArcLeftBoundaryParameter
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) : UnitSphere :=
  domains.curveHomeomorph.symm
    ⟨planeComplexHomeomorph.symm
        (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ),
      data.plane_normalizedInverseArcLeftEndpoint_mem_curve center_norm radius_pos radius_lt_two
        energy_lt_top⟩

noncomputable def normalizedInverseArcRightBoundaryParameter
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) : UnitSphere :=
  domains.curveHomeomorph.symm
    ⟨planeComplexHomeomorph.symm
        (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ),
      data.plane_normalizedInverseArcRightEndpoint_mem_curve center_norm radius_pos radius_lt_two
        energy_lt_top⟩

theorem normalizedInverseArcLeftBoundaryParameter_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    r (data.normalizedInverseArcLeftBoundaryParameter center center_norm radius radius_pos
        radius_lt_two energy_lt_top) =
      planeComplexHomeomorph.symm
        (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) := by
  rw [← domains.coe_curveHomeomorph_apply]
  simp [normalizedInverseArcLeftBoundaryParameter]

theorem normalizedInverseArcRightBoundaryParameter_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    r (data.normalizedInverseArcRightBoundaryParameter center center_norm radius radius_pos
        radius_lt_two energy_lt_top) =
      planeComplexHomeomorph.symm
        (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) := by
  rw [← domains.coe_curveHomeomorph_apply]
  simp [normalizedInverseArcRightBoundaryParameter]

noncomputable def normalizedInverseArcBoundaryParameters
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_ne :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two ≠
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos radius_lt_two :=
  {
    left := data.normalizedInverseArcLeftBoundaryParameter center center_norm radius radius_pos
      radius_lt_two energy_lt_top
    right := data.normalizedInverseArcRightBoundaryParameter center center_norm radius radius_pos
      radius_lt_two energy_lt_top
    left_eval := data.normalizedInverseArcLeftBoundaryParameter_apply center center_norm radius
      radius_pos radius_lt_two energy_lt_top
    right_eval := data.normalizedInverseArcRightBoundaryParameter_apply center center_norm radius
      radius_pos radius_lt_two energy_lt_top
    left_ne_right := by
      intro parameters_eq
      apply endpoints_ne
      apply Subtype.ext
      apply planeComplexHomeomorph.symm.injective
      simpa only [normalizedInverseArcLeftBoundaryParameter_apply,
        normalizedInverseArcRightBoundaryParameter_apply] using congrArg r parameters_eq }

namespace NormalizedInverseArcNoncollisionRouteData

noncomputable def boundaryParameters
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    (route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two)
    (n : ℕ)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center (radii (route.indices n)) < ∞) :
    NormalizedInverseArcBoundaryParameters data center center_norm (radii (route.indices n))
      (radii_pos (route.indices n)) (radii_lt_two (route.indices n)) :=
  data.normalizedInverseArcBoundaryParameters center center_norm (radii (route.indices n))
    (radii_pos (route.indices n)) (radii_lt_two (route.indices n)) energy_lt_top
    (route.endpoints_ne n)

theorem eventually_boundaryParameters_nonempty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    (route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two) :
    ∀ᶠ n in atTop,
      Nonempty (NormalizedInverseArcBoundaryParameters data center center_norm
        (radii (route.indices n)) (radii_pos (route.indices n))
        (radii_lt_two (route.indices n))) := by
  filter_upwards [route.energy_lt_top] with n energy_lt_top
  exact ⟨route.boundaryParameters data center center_norm n energy_lt_top⟩

end NormalizedInverseArcNoncollisionRouteData

end

end JordanInsideRiemannData

end Submission
