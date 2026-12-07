import Submission.P2M.Sol_a1bc9cb3c57f43ca9d79aebbb895d745
import Submission.Definitions.Def_Geometry_Equichordal_CurveLocalDegree
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open Geometry.Equichordal Topology Filter Set
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_local_power_chart {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (a : M) (hnonconst : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (V : Set M) (hV : V ∈ 𝓝 a) :
    0 < curveLocalDegree f a ∧
      ∃ c : OpenPartialHomeomorph M ℂ,
        a ∈ c.source ∧ c.source ⊆ V ∧ c a = 0 ∧
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c c.source ∧
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target ∧
        MapsTo f c.source (chartAt ℂ (f a)).source ∧
        ∀ x ∈ c.source, (chartAt ℂ (f a)) (f x) =
          (chartAt ℂ (f a)) (f a) + c x ^ curveLocalDegree f a := by
  first
    | (revert M N f hf a hnonconst V hV; exact @_root_.P2M_Sol_a1bc9cb3c57f43ca9d79aebbb895d745.solution)
    | (revert M N f hf a hnonconst V hV; exact no_implicit_lambda% _root_.P2M_Sol_a1bc9cb3c57f43ca9d79aebbb895d745.solution)
    | (revert M N f hf a hnonconst V hV; exact _root_.P2M_Sol_a1bc9cb3c57f43ca9d79aebbb895d745.solution)
    | (apply _root_.P2M_Sol_a1bc9cb3c57f43ca9d79aebbb895d745.solution <;> assumption)
    | exact _root_.P2M_Sol_a1bc9cb3c57f43ca9d79aebbb895d745.solution
    | (intros; apply _root_.P2M_Sol_a1bc9cb3c57f43ca9d79aebbb895d745.solution <;> assumption)
