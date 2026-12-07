import Submission.P2M.Sol_a453b2e5d26b43ff84b7ed497826bb86
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Topology Filter Set Function
open scoped Manifold ContDiff


set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_power_descent_of_germ {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f g : ℂ → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g 0)
    (d : ℕ) (hd : 0 < d)
    (hseed : f =ᶠ[𝓝 0] (fun z => g (z ^ d))) :
    ∃ G : ℂ → Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G ∧
      (∀ z, G (z ^ d) = f z) ∧ G =ᶠ[𝓝 0] g ∧
      range G = range f ∧
      ∀ G' : ℂ → Y, (∀ z, G' (z ^ d) = f z) → G' = G := by
  first
    | (revert Y E f g hf hg d hd hseed; exact @_root_.P2M_Sol_a453b2e5d26b43ff84b7ed497826bb86.solution)
    | (revert Y E f g hf hg d hd hseed; exact no_implicit_lambda% _root_.P2M_Sol_a453b2e5d26b43ff84b7ed497826bb86.solution)
    | (revert Y E f g hf hg d hd hseed; exact _root_.P2M_Sol_a453b2e5d26b43ff84b7ed497826bb86.solution)
    | (apply _root_.P2M_Sol_a453b2e5d26b43ff84b7ed497826bb86.solution <;> assumption)
    | exact _root_.P2M_Sol_a453b2e5d26b43ff84b7ed497826bb86.solution
    | (intros; apply _root_.P2M_Sol_a453b2e5d26b43ff84b7ed497826bb86.solution <;> assumption)
