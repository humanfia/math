import Submission.P2M.Sol_85817626e3c6423c89b7a46f309bd8ac
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.IsLocalHomeomorph

open Set Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isLocalHomeomorph_complex_manifold {X : Type*} [TopologicalSpace X]
    (p : X → ℂ) (hp : IsLocalHomeomorph p) :
    ∃ c : ChartedSpace ℂ X,
      (∀ x, (c.chartAt x : X → ℂ) = p) ∧
      (letI := c; IsManifold 𝓘(ℂ, ℂ) ω X ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p) := by
  first
    | (revert X p hp; exact @_root_.P2M_Sol_85817626e3c6423c89b7a46f309bd8ac.solution)
    | (revert X p hp; exact no_implicit_lambda% _root_.P2M_Sol_85817626e3c6423c89b7a46f309bd8ac.solution)
    | (revert X p hp; exact _root_.P2M_Sol_85817626e3c6423c89b7a46f309bd8ac.solution)
    | (apply _root_.P2M_Sol_85817626e3c6423c89b7a46f309bd8ac.solution <;> assumption)
    | exact _root_.P2M_Sol_85817626e3c6423c89b7a46f309bd8ac.solution
    | (intros; apply _root_.P2M_Sol_85817626e3c6423c89b7a46f309bd8ac.solution <;> assumption)
