import Submission.Obl.SphereFlow__connection_regularity.Metric

/-!
Regularity of a torsion-free metric-compatible connection. The seed bridge upgrades
the global compatibility hypothesis; the local Koszul and inverse-metric arguments
then show that the covariant derivative of each smooth field is a smooth hom section.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__connection_regularity

theorem _root_.Submission.SphereFlow.connection_regularity :
    ∀ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M]
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)),
    ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
    ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)),
    cov.torsion = 0 →
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov →
    CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g hg cov htor hmet
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ ↦ rfl⟩
  exact contMDiffCovariantDerivative_of_leviCivita
    (Submission.Seed.SphereBridge.isLeviCivitaConnection cov htor hmet)

end Submission.Obl.SphereFlow__connection_regularity
