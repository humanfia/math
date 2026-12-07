import Submission.P2M.Sol_c423237f7ec14f51815bf2e2b2ccf24a
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.OpenQuotient

open Topology Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_descent_to_manifold_of_open_analytic_surjection {X Y M E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (q : X → Y) (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q)
    (hopen : IsOpenQuotientMap q)
    (g : X → M) (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hker : ∀ x y, q x = q y → g x = g y) :
    ∃! h : Y → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω h ∧ h ∘ q = g := by
  first
    | (revert X Y M E q hq hopen g hg hker; exact @_root_.P2M_Sol_c423237f7ec14f51815bf2e2b2ccf24a.solution)
    | (revert X Y M E q hq hopen g hg hker; exact no_implicit_lambda% _root_.P2M_Sol_c423237f7ec14f51815bf2e2b2ccf24a.solution)
    | (revert X Y M E q hq hopen g hg hker; exact _root_.P2M_Sol_c423237f7ec14f51815bf2e2b2ccf24a.solution)
    | (apply _root_.P2M_Sol_c423237f7ec14f51815bf2e2b2ccf24a.solution <;> assumption)
    | exact _root_.P2M_Sol_c423237f7ec14f51815bf2e2b2ccf24a.solution
    | (intros; apply _root_.P2M_Sol_c423237f7ec14f51815bf2e2b2ccf24a.solution <;> assumption)
