import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Restart
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-!
# Restarts supplied by short-time existence

The local-existence dependency gives a positive restart lifespan at every
interior time. It does not give a uniform lower bound for these lifespans.
-/

open Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

open Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Every positive-time slice has a smooth short-time restart. -/
theorem exists_interior_restart
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g) cov)
    (k : ℝ) {phi : M → ℝ} {T a : ℝ} {w : ℝ → M → ℝ}
    (hw : Solution g cov k phi (T : WithTop ℝ) w) (ha : 0 < a) (haT : a < T) :
    ∃ (tau : ℝ) (u : ℝ → M → ℝ), 0 < tau ∧
      Solution g cov k (w a) (tau : WithTop ℝ) u ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ p.1 < tau} := by
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | p.1 ∈ Ioo 0 T} := by
    simpa only [mem_Ioo, WithTop.coe_lt_coe] using hw.2.1
  have hphi : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w a) :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contMDiff_slice
      isOpen_Ioo hs ⟨ha, haT⟩
  exact Submission.SphereFlow.SurfaceParabolic.short_time g hdim hg cov hcov htor hmet k (w a) hphi

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
