import Submission.P2M.Sol_8fe23d468919491689e598e65652081c
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.contMDiff_of_continuous_of_nonconstant_comp {X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (p : Y → E) (q : X → Y)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hnon : ∀ y, ¬ ∀ᶠ z in 𝓝 y, p z = p y)
    (hq : Continuous q)
    (hpq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (p ∘ q)) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q := by
  first
    | (revert X Y E p q hp hnon hq hpq; exact @_root_.P2M_Sol_8fe23d468919491689e598e65652081c.solution)
    | (revert X Y E p q hp hnon hq hpq; exact no_implicit_lambda% _root_.P2M_Sol_8fe23d468919491689e598e65652081c.solution)
    | (revert X Y E p q hp hnon hq hpq; exact _root_.P2M_Sol_8fe23d468919491689e598e65652081c.solution)
    | (apply _root_.P2M_Sol_8fe23d468919491689e598e65652081c.solution <;> assumption)
    | exact _root_.P2M_Sol_8fe23d468919491689e598e65652081c.solution
    | (intros; apply _root_.P2M_Sol_8fe23d468919491689e598e65652081c.solution <;> assumption)
