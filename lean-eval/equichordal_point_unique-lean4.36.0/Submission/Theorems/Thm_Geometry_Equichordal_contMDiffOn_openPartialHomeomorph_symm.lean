import Submission.P2M.Sol_bdef3d79581947079be12ebef3debdaf
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Set
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.contMDiffOn_openPartialHomeomorph_symm {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm e.target := by
  first
    | (revert M N e he; exact @_root_.P2M_Sol_bdef3d79581947079be12ebef3debdaf.solution)
    | (revert M N e he; exact no_implicit_lambda% _root_.P2M_Sol_bdef3d79581947079be12ebef3debdaf.solution)
    | (revert M N e he; exact _root_.P2M_Sol_bdef3d79581947079be12ebef3debdaf.solution)
    | (apply _root_.P2M_Sol_bdef3d79581947079be12ebef3debdaf.solution <;> assumption)
    | exact _root_.P2M_Sol_bdef3d79581947079be12ebef3debdaf.solution
    | (intros; apply _root_.P2M_Sol_bdef3d79581947079be12ebef3debdaf.solution <;> assumption)
