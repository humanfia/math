import Submission.Seed.SphereBridge

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- At a prescribed point, a metric orthonormal basis is represented by global
smooth vector fields. -/
theorem exists_orthonormal_smooth_frame
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    ∃ X : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y,
      (∀ i, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X i y))) ∧
      ∀ i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0 := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    stdOrthonormalBasis ℝ (TangentSpace I x)
  choose X hX hXe using fun i => Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (b i)
  refine ⟨X, hX, ?_⟩
  intro i j
  change inner ℝ (X i x) (X j x) = _
  rw [hXe i, hXe j]
  exact b.inner_eq_ite i j

end Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar
