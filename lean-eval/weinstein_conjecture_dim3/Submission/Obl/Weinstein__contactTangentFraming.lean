import Mathlib
import ChallengeDeps
import Submission.Obl.Weinstein__contactTangentFraming.CircleAtlas
import Submission.Obl.Weinstein__contactTangentFraming.CircleLift
import Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces
import Submission.Obl.Weinstein__circleRootDetectedOnSurfaces

open Submission.Obl.Weinstein__contactTangentFraming

theorem Submission.Weinstein.contactTangentFraming : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ V : Fin 3 → @LeanEval.Geometry.WeinsteinConjecture3DProblem.SmoothVectorField E H M _ _ _ _ _ I _, ∀ x : M, LinearIndependent ℝ (fun j : Fin 3 => V j x) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ a da ha
  obtain ⟨c, hc⟩ := exists_tangent_circle_cocycle ha
  have hsurfaces := Submission.Weinstein.tangentCircleRootsOnSurfaces E H I M c hc
  have hroot := Submission.Weinstein.circleRootDetectedOnSurfaces E H I M c hsurfaces
  have hdim : Module.finrank ℝ E < 4 := by
    rw [Fact.out (p := Module.finrank ℝ E = 3)]
    decide
  exact smooth_frame_of_circle_root hdim c hc hroot
