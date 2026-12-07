import Submission.P2M.Sol_0f5a78abdb28400ea238cf98432ae580
import Submission.Definitions.Def_Geometry_Equichordal_CurveLocalDegree
import Mathlib.Topology.NhdsWithin

open Geometry.Equichordal Topology Filter Metric Set
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_exists_local_fiber_count {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (a : M) (hnonconst : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (V : Set M) (hV : V ∈ 𝓝 a) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ U ⊆ V ∧
      ∀ᶠ y in 𝓝[≠] (f a), (U ∩ f ⁻¹' {y}).Finite ∧
        (U ∩ f ⁻¹' {y}).ncard = curveLocalDegree f a := by
  first
    | (revert M N f hf a hnonconst V hV; exact @_root_.P2M_Sol_0f5a78abdb28400ea238cf98432ae580.solution)
    | (revert M N f hf a hnonconst V hV; exact no_implicit_lambda% _root_.P2M_Sol_0f5a78abdb28400ea238cf98432ae580.solution)
    | (revert M N f hf a hnonconst V hV; exact _root_.P2M_Sol_0f5a78abdb28400ea238cf98432ae580.solution)
    | (apply _root_.P2M_Sol_0f5a78abdb28400ea238cf98432ae580.solution <;> assumption)
    | exact _root_.P2M_Sol_0f5a78abdb28400ea238cf98432ae580.solution
    | (intros; apply _root_.P2M_Sol_0f5a78abdb28400ea238cf98432ae580.solution <;> assumption)
