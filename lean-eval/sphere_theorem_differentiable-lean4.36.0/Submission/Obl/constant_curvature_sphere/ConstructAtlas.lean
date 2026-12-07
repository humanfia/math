import Submission.Obl.constant_curvature_sphere.LocalSphericalFrame
import Submission.Obl.constant_curvature_sphere.LocalSphericalPairs

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Each vector of a local parallel frame is a local spherical pair. -/
def LocalSphericalFrame.pair {x₀ : M} (P : LocalSphericalFrame cov x₀) (v : ℝ × E) :
    LocalSphericalPair cov P.baseSet where
  scalar := fun y ↦ (P.value y v).1
  vector := fun y ↦ (P.value y v).2
  scalar_smooth := P.scalar_smooth v
  vector_smooth := P.vector_smooth v
  scalar_deriv := P.scalar_deriv v
  vector_deriv := P.vector_deriv v

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Local uniqueness makes changes between parallel frames locally constant. -/
noncomputable def sphericalAtlas_of_localFrames (hmet : IsMetricCompatible cov)
    (P : ∀ x : M, LocalSphericalFrame cov x) : SphericalAtlas cov where
  atlas :=
    { baseSet := fun i ↦ (P i).baseSet
      open_baseSet := fun i ↦ (P i).open_baseSet
      mem_baseSet := fun i ↦ (P i).mem_baseSet
      coord := fun i y ↦ (P i).value y |>.symm
      change_constant := by
        intro i j x hix hjx v
        let c := ((P i).value x).symm ((P j).value x v)
        let p := ((P i).pair c).restrict (V := (P i).baseSet ∩ (P j).baseSet) inter_subset_left
        let q := ((P j).pair v).restrict (V := (P i).baseSet ∩ (P j).baseSet) inter_subset_right
        have he₀ : (P i).value x c = (P j).value x v := ((P i).value x).apply_symm_apply _
        have he := LocalSphericalPair.eventuallyEq hmet p q
          ((P i).open_baseSet.inter (P j).open_baseSet) ⟨hix, hjx⟩
          (congrArg Prod.fst he₀) (congrArg Prod.snd he₀)
        filter_upwards [he] with y hy
        have heq : (P i).value y c = (P j).value y v := Prod.ext hy.1 hy.2
        change ((P i).value y).symm ((P j).value y v) = c
        rw [← heq, Equiv.symm_apply_apply] }
  scalar_smooth := fun i ↦ (P i).scalar_smooth
  vector_smooth := fun i ↦ (P i).vector_smooth
  scalar_deriv := fun i ↦ (P i).scalar_deriv
  vector_deriv := fun i ↦ (P i).vector_deriv

variable [CompleteSpace E] [ContMDiffCovariantDerivative cov ∞]

/-- A curvature-one torsion-free metric connection has a spherical flat atlas. -/
theorem exists_sphericalAtlas (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hR : ∀ X Y Z : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I I.tangent ∞ (T% Z) → ∀ x,
        curv cov X Y Z x = inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x) :
    Nonempty (SphericalAtlas cov) := by
  classical
  exact ⟨sphericalAtlas_of_localFrames hmet
    (fun x ↦ Classical.choice (exists_local_sphericalFrame cov htor hmet hR x))⟩

end Submission.Obl.constant_curvature_sphere
