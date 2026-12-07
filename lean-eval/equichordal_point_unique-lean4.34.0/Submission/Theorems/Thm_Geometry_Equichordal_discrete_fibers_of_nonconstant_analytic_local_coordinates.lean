import Submission.P2M.Sol_9c8ff0d264de44cbb67b1b979240a8b3
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.DiscreteSubset

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.discrete_fibers_of_nonconstant_analytic_local_coordinates {X Y E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → Y) (s : X → OpenPartialHomeomorph ℂ X)
    (hs : ∀ x, x ∈ (s x).target) (k : X → Y → E)
    (han : ∀ x, AnalyticAt ℂ (fun z => k x (f (s x z))) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x), k x (f (s x z)) = k x (f x)) :
    ∀ y : Y, IsDiscrete (f ⁻¹' {y}) := by
  first
    | (revert X Y E f s hs k han hnon; exact @_root_.P2M_Sol_9c8ff0d264de44cbb67b1b979240a8b3.solution)
    | (revert X Y E f s hs k han hnon; exact no_implicit_lambda% _root_.P2M_Sol_9c8ff0d264de44cbb67b1b979240a8b3.solution)
    | (revert X Y E f s hs k han hnon; exact _root_.P2M_Sol_9c8ff0d264de44cbb67b1b979240a8b3.solution)
    | (apply _root_.P2M_Sol_9c8ff0d264de44cbb67b1b979240a8b3.solution <;> assumption)
    | exact _root_.P2M_Sol_9c8ff0d264de44cbb67b1b979240a8b3.solution
    | (intros; apply _root_.P2M_Sol_9c8ff0d264de44cbb67b1b979240a8b3.solution <;> assumption)
