import Submission.P2M.Sol_e699764d20b14c67b1938fd51d7eaddb
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.contMDiff_of_continuous_of_manifold_comp {X Y M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (p : Y → M) (q : X → Y)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hnon : ∀ y, ¬ ∀ᶠ z in 𝓝 y, p z = p y)
    (hq : Continuous q)
    (hpq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (p ∘ q)) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q := by
  first
    | (revert X Y M E p q hp hnon hq hpq; exact @_root_.P2M_Sol_e699764d20b14c67b1938fd51d7eaddb.solution)
    | (revert X Y M E p q hp hnon hq hpq; exact no_implicit_lambda% _root_.P2M_Sol_e699764d20b14c67b1938fd51d7eaddb.solution)
    | (revert X Y M E p q hp hnon hq hpq; exact _root_.P2M_Sol_e699764d20b14c67b1938fd51d7eaddb.solution)
    | (apply _root_.P2M_Sol_e699764d20b14c67b1938fd51d7eaddb.solution <;> assumption)
    | exact _root_.P2M_Sol_e699764d20b14c67b1938fd51d7eaddb.solution
    | (intros; apply _root_.P2M_Sol_e699764d20b14c67b1938fd51d7eaddb.solution <;> assumption)
