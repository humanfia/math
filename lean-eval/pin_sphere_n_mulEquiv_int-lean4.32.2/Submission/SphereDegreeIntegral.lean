import Submission.SphereDegreeForm
import Submission.SphereFineApprox

open scoped ContDiff

noncomputable section

namespace Submission.SphereDegreeIntegral

open MeasureTheory Set
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- The ordinary coordinate model of the cubical domain. -/
abbrev CubeAmbient (m : ℕ) :=
  Fin (m + 1) → ℝ

/-- The closed unit cube in ordinary coordinates. -/
def unitCube (m : ℕ) : Set (CubeAmbient m) :=
  Icc 0 1

/-- Normalize the raw map of a controlled smooth approximation. -/
def normalized
    {q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) : Target m :=
  NormedSpace.normalize (a.toApproximation.raw v)

@[fun_prop]
theorem contDiff_normalized
    {q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : SphereFineApprox.Approximation q) :
    ContDiff ℝ ∞ (normalized a) := by
  have hraw : ContDiff ℝ ∞ a.toApproximation.raw :=
    a.toApproximation.contDiff_raw
  change ContDiff ℝ ∞
    (fun v => ‖a.toApproximation.raw v‖⁻¹ •
      a.toApproximation.raw v)
  exact
    ((hraw.norm ℝ a.toApproximation.raw_ne_zero).inv fun v =>
      norm_ne_zero_iff.mpr
        (a.toApproximation.raw_ne_zero v)).smul hraw

theorem norm_normalized
    {q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    ‖normalized a v‖ = 1 :=
  NormedSpace.norm_normalize
    (a.toApproximation.raw_ne_zero v)

/-- Pull back the standard sphere volume form along an ambient map. -/
def mapPulledVolume
    (F : CubeAmbient m → Target m)
    (v : CubeAmbient m) :
    CubeAmbient m [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  (SphereDegreeForm.volumeForm m (F v)).compContinuousLinearMap
    (fderiv ℝ F v)

/-- The oriented Jacobian density of an ambient sphere map. -/
def mapDensity
    (F : CubeAmbient m → Target m)
    (v : CubeAmbient m) : ℝ :=
  mapPulledVolume F v fun i => Pi.single i 1

/-- The real integral degree of a smooth ambient sphere map. -/
def mapDegree
    (F : CubeAmbient m → Target m) : ℝ :=
  ∫ v in unitCube m, mapDensity F v

theorem continuous_mapDensity
    {F : CubeAmbient m → Target m}
    (hF : ContDiff ℝ ∞ F) :
    Continuous (mapDensity F) := by
  unfold mapDensity mapPulledVolume
  have hderiv : Continuous (fun v => fderiv ℝ F v) :=
    hF.continuous_fderiv (by simp)
  have hform :
      Continuous (fun v => SphereDegreeForm.volumeForm m (F v)) :=
    (SphereDegreeForm.volumeForm m).continuous.comp hF.continuous
  have hcomp : Continuous (fun v =>
      ContinuousAlternatingMap.compContinuousLinearMapCLM
        (fderiv ℝ F v) (SphereDegreeForm.volumeForm m (F v))) :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      hderiv).clm_apply hform
  exact (continuous_eval_const (fun i => Pi.single i 1)).comp hcomp

/-- The real integral degree of a controlled smooth representative.  No
normalization by the volume of the sphere is needed for detecting powers. -/
def degree
    {q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : SphereFineApprox.Approximation q) : ℝ :=
  mapDegree (normalized a)

theorem integrableOn_density
    {q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : SphereFineApprox.Approximation q) :
    IntegrableOn (mapDensity (normalized a)) (unitCube m) :=
  (continuous_mapDensity (contDiff_normalized a)).continuousOn.integrableOn_compact
    isCompact_Icc

end Submission.SphereDegreeIntegral
