import Submission.P2M.Sol_bd33805bfd154288a86181677d35c71d
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Topology Filter Set IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.contMDiff_eq_of_eventuallyEq {X Y E : Type*}
    [TopologicalSpace X] [PreconnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f g : X → Y)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (x₀ : X) (hseed : f =ᶠ[𝓝 x₀] g) : f = g := by
  first
    | (revert X Y E f g hf hg x₀ hseed; exact @_root_.P2M_Sol_bd33805bfd154288a86181677d35c71d.solution)
    | (revert X Y E f g hf hg x₀ hseed; exact no_implicit_lambda% _root_.P2M_Sol_bd33805bfd154288a86181677d35c71d.solution)
    | (revert X Y E f g hf hg x₀ hseed; exact _root_.P2M_Sol_bd33805bfd154288a86181677d35c71d.solution)
    | (apply _root_.P2M_Sol_bd33805bfd154288a86181677d35c71d.solution <;> assumption)
    | exact _root_.P2M_Sol_bd33805bfd154288a86181677d35c71d.solution
    | (intros; apply _root_.P2M_Sol_bd33805bfd154288a86181677d35c71d.solution <;> assumption)
