import Submission.Obl.constant_curvature_sphere.WeakMetric

open Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace Submission.Obl.constant_curvature_sphere

section SmoothConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- A smooth connection takes a smooth vector field to a smooth hom-bundle section. -/
theorem contMDiff_cov {Y : ∀ x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (cov Y x)) := by
  have h := (ContMDiffCovariantDerivative.contMDiff (cov := cov) (k := ∞)).contMDiff
    (σ := Y) (by simpa using hY.contMDiffOn)
  exact contMDiffOn_univ.mp h

/-- The covariant derivative of two smooth vector fields is smooth. -/
theorem contMDiff_cov_apply {X Y : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (cov Y x (X x))) :=
  (contMDiff_cov cov hY).clm_bundle_apply hX

end SmoothConnection

section LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include htor hmet

/-- The supplied smooth metric-compatible torsion-free connection proves regularity of
Mathlib's canonical Levi-Civita connection. -/
theorem contMDiff_leviCivitaConnection :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞ := by
  constructor
  constructor
  intro Y hY
  have hYs : ContMDiff I I.tangent ∞ (T% Y) := by
    simpa using contMDiffOn_univ.mp hY
  have he : cov Y = leviCivitaConnection I M Y := by
    funext x
    ext v
    exact Submission.Seed.SphereBridge.apply_eq_leviCivitaConnection cov htor hmet
      ((hYs x).mdifferentiableAt (by simp)) v
  simpa only [he] using (contMDiff_cov cov hYs).contMDiffOn

/-- On smooth vector fields, the challenge's curvature agrees with the curvature of
Mathlib's canonical Levi-Civita connection. -/
theorem curv_eq_leviCivitaConnection
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) :
    LeanEval.Geometry.SphereTheorem.curv cov X Y Z =
      LeanEval.Geometry.SphereTheorem.curv (leviCivitaConnection I M) X Y Z := by
  have he (W : ∀ x : M, TangentSpace I x)
      (hW : ContMDiff I I.tangent ∞ (T% W)) :
      cov W = leviCivitaConnection I M W := by
    funext x
    ext v
    exact Submission.Seed.SphereBridge.apply_eq_leviCivitaConnection cov htor hmet
      ((hW x).mdifferentiableAt (by simp)) v
  have hZY := he _ (contMDiff_cov_apply cov hY hZ)
  have hZX := he _ (contMDiff_cov_apply cov hX hZ)
  funext x
  unfold LeanEval.Geometry.SphereTheorem.curv
  rw [congr_fun hZY x, congr_fun hZX x, he Z hZ]

end LeviCivita

end Submission.Obl.constant_curvature_sphere
