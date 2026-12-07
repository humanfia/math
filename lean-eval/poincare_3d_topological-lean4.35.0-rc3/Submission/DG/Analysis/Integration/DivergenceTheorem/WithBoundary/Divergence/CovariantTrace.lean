-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Operator/Divergence.lean, DifferentialGeometry/Geometry/Operator/DivergenceNaturality.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/CovariantTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Bundle.ContinuousLinearMapSection.Basic
import Submission.DG.Geometry.Connection.ConnectionForm
import Submission.DG.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Geometry.Curvature.Naturality.Pullback.Cross
import Submission.DG.Geometry.Curvature.Naturality.OpenSubtype
import Submission.DG.Geometry.Connection.DivergenceCovariantTrace
import Submission.DG.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Operator/Divergence.lean ======
section


noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem divergence_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (divergence (I := I) cov X) := by
  apply contMDiff_linearMap_trace (F := E) (V := TangentSpace I)
  rw [← contMDiffOn_univ]
  exact hcov.contMDiff.contMDiff X.contMDiff.contMDiffOn

omit [CompleteSpace E] in
theorem divergence_contMDiffAt_partial [T2Space M]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {X : P → ∀ x : M, TangentSpace I x} {p : P × M} {m : ℕ∞} {n : ℕ∞ω}
    (hX : ContMDiffAt (IP.prod I) I.tangent n
      (fun q => (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)) p)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) :
    ContMDiffAt (IP.prod I) 𝓘(ℝ) m (fun q => divergence cov (X q.1) q.2) p :=
  (hcov.contMDiffAt_partial hX hmn).trace_bundle

theorem leviCivita_divergence_contMDiff
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ) ∞
      (divergence (I := I)
        (Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g) X) :=
  divergence_contMDiff
    (Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
    (Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivative
      (I := I) g) X

end Operator
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Divergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/DivergenceNaturality.lean ======
section


namespace DifferentialGeometry.Geometry.Operator

open Bundle Curvature Connection
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem divergence_metricCov_pullbackCross [T2Space M]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergence (metricCov (Diffeomorph.pullbackMetricCross g Φ)) X x =
      divergence (metricCov g) (pushFwdSectionCross Φ X) (Φ x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let e := Φ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  let A := (metricCov (Diffeomorph.pullbackMetricCross g Φ) X x).toLinearMap
  let B := (metricCov g (pushFwdSectionCross Φ X) (Φ x)).toLinearMap
  have he : B = e.toLinearEquiv.conj A := by
    ext v
    have h := metricCov_pullbackCross g Φ X x (e.symm v)
    change e (A (e.symm v)) = B (e (e.symm v)) at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  change LinearMap.trace ℝ (TangentSpace I x) A = LinearMap.trace ℝ (TangentSpace J (Φ x)) B
  rw [he, LinearMap.trace_conj']

theorem divergence_metricCov_restrictOpen [T2Space M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) :
    divergence (metricCov (g.restrictOpen U)) (restrictOpenTangentSection U X) x =
      divergence (metricCov g) X x.1 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have he : metricCov (g.restrictOpen U) (restrictOpenTangentSection U X) x = metricCov g X x.1 := by
    ext v
    exact metricCov_restrictOpen_globalSection g U X x v
  change LinearMap.trace ℝ E _ = LinearMap.trace ℝ E _
  rw [he]

end

end DifferentialGeometry.Geometry.Operator
end
-- ====== end DifferentialGeometry/Geometry/Operator/DivergenceNaturality.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/CovariantTrace.lean ======
section


namespace DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

open Bundle Geometry.Curvature Geometry.Connection Geometry.Operator
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem divergence_g_with_boundary_eq_divergence_metricCov [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceGWithBoundary g X x = divergence (metricCov g) X x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hleft := (divergence_g_with_boundary_contMDiff g X).continuous.continuousAt (x := x)
  have hright := (leviCivita_divergence_contMDiff g X).continuous.continuousAt (x := x)
  by_contra hne
  have hev := (hleft.sub hright).eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨y, hy, hyint⟩ := mem_closure_iff_nhds.mp (I.dense_interior (M := M) x) _ hev
  apply hy
  apply sub_eq_zero.mpr
  exact (divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint g X hyint).trans
    (divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X hyint)

theorem divergence_g_with_boundary_pullbackCross [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceGWithBoundary (Diffeomorph.pullbackMetricCross g Φ) X x =
      divergenceGWithBoundary g (pushFwdSectionCross Φ X) (Φ x) := by
  rw [divergence_g_with_boundary_eq_divergence_metricCov, divergence_g_with_boundary_eq_divergence_metricCov]
  exact divergence_metricCov_pullbackCross g Φ X x

theorem divergence_g_with_boundary_restrictOpen [T2Space M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) :
    divergenceGWithBoundary (g.restrictOpen U) (restrictOpenTangentSection U X) x =
      divergenceGWithBoundary g X x.1 := by
  rw [divergence_g_with_boundary_eq_divergence_metricCov, divergence_g_with_boundary_eq_divergence_metricCov]
  exact divergence_metricCov_restrictOpen g U X x


end

end DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/CovariantTrace.lean ======
