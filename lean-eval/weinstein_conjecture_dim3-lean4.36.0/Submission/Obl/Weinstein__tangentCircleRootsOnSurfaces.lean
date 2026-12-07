import Mathlib
import ChallengeDeps
import Submission.Lib.TangentCircle
import Submission.Obl.Weinstein__surfaceTangentMonomorphismThree
import Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames
import Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces.AxialFrames

set_option linter.unusedVariables false

/-! # Square roots of an axial tangent cocycle on embedded surfaces -/

theorem Submission.Weinstein.tangentCircleRootsOnSurfaces : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] (c : Submission.Lib.TangentCircle.CircleCocycle I M), Submission.Lib.TangentCircle.CircleCocycle.PresentsTangent c → Submission.Lib.TangentCircle.CircleCocycle.HasSquareRootsOnSurfaces c := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ c hc s _ _ _ hf hinj
  obtain ⟨a, ha, ha_inj⟩ := Submission.Weinstein.surfaceTangentMonomorphismThree s
  obtain ⟨L, hL_inj, hL_cont, hL_change⟩ :=
    Submission.Weinstein.compareImmersedSurfaceAxialFrames E H I M c hc s
      (Subtype.val : s → M) hf hinj a ha ha_inj
  exact Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces.hasSquareRootOver_of_axialFrames
    c hf L hL_inj hL_cont hL_change
