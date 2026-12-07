import Submission.P2M.Sol_5d2fe30ff7d34bfd9c44e123f6385316
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DiscreteSubset
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.RemovableSingularity

open Filter Topology Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_proper_lift_curve_discrete_extension {M E X Y : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [T1Space M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace X] [T3Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace Y]
    (p : X → Y) (hp : IsProperMap p) (S : Set M)
    (hSc : IsClosed S) (hSd : IsDiscrete S)
    (F : M → X) (g : M → Y) (hg : Continuous g)
    (hF : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F Sᶜ)
    (hbase : EqOn (p ∘ F) g Sᶜ)
    (hfinite : ∀ a ∈ S, (p ⁻¹' {g a}).Finite) :
    ∃! G : M → X, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G ∧
      EqOn G F Sᶜ ∧ p ∘ G = g := by
  first
    | (revert M E X Y p hp S hSc hSd F g hg hF hbase hfinite; exact @_root_.P2M_Sol_5d2fe30ff7d34bfd9c44e123f6385316.solution)
    | (revert M E X Y p hp S hSc hSd F g hg hF hbase hfinite; exact no_implicit_lambda% _root_.P2M_Sol_5d2fe30ff7d34bfd9c44e123f6385316.solution)
    | (revert M E X Y p hp S hSc hSd F g hg hF hbase hfinite; exact _root_.P2M_Sol_5d2fe30ff7d34bfd9c44e123f6385316.solution)
    | (apply _root_.P2M_Sol_5d2fe30ff7d34bfd9c44e123f6385316.solution <;> assumption)
    | exact _root_.P2M_Sol_5d2fe30ff7d34bfd9c44e123f6385316.solution
    | (intros; apply _root_.P2M_Sol_5d2fe30ff7d34bfd9c44e123f6385316.solution <;> assumption)
