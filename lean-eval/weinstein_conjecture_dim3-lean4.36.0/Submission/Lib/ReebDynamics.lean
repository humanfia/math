import ChallengeDeps

namespace Submission.Lib.ReebDynamics

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open scoped ContDiff Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth field as a continuous map into the total space of the tangent bundle.
The compact-open topology on these maps compares fields in bundle coordinates. -/
def sectionMap (X : SmoothVectorField I (M := M)) : C(M, TangentBundle I M) :=
  ⟨fun x ↦ ⟨x, X x⟩, X.contMDiff.continuous⟩

/-- Data for a nondegenerate contact form. At every positive-time return, including
a multiple cover, the time map fixes no nonzero vector in the contact plane. -/
structure BumpyReebFlow where
  form : OneForm I (M := M)
  dform : TwoForm I (M := M)
  field : SmoothVectorField I (M := M)
  contact : IsContactForm3 I form dform
  reeb : IsReebVectorField I form dform field
  flow : Flow ℝ M
  smooth : ContMDiff ((𝓘(ℝ, ℝ)).prod I) I ∞ (fun p : ℝ × M ↦ flow p.1 p.2)
  integral : ∀ x : M, IsIntegralCurve I field (fun t ↦ flow t x)
  nondegenerate : ∀ (x : M) (T : ℝ), 0 < T → ∀ (h : flow T x = x) (v : TangentSpace I x),
    form x v = 0 →
    Eq.ndrec (motive := fun y ↦ TangentSpace I y) (mfderiv I I (flow T) x v) h = v → v = 0

end Submission.Lib.ReebDynamics
