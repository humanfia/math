import Submission.P2M.Sol_98d3453015224dbb96ede79023221c43
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_manifold_of_open_parameter_cover {I M : Type*} [TopologicalSpace M]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (q : ∀ i, U i → M) (hq : ∀ i, IsOpenEmbedding (q i))
    (hcover : ∀ x : M, ∃ i, ∃ z : U i, q i z = x)
    (hchange : ∀ i j (z : U i) (w : U j), q i z = q j w →
      ∃ e : OpenPartialHomeomorph ℂ ℂ,
        z.1 ∈ e.source ∧ e z.1 = w.1 ∧ AnalyticOnNhd ℂ e e.source ∧
        ∃ hs : e.source ⊆ U i, ∃ ht : e.target ⊆ U j,
          ∀ t (hts : t ∈ e.source),
            q i ⟨t, hs hts⟩ = q j ⟨e t, ht (e.map_source hts)⟩) :
    ∃ A : I → OpenPartialHomeomorph ℂ M,
      (∀ i, (A i).source = U i) ∧
      (∀ i (z : U i), A i z.1 = q i z) ∧
      (∀ i j, AnalyticOnNhd ℂ ((A i).trans (A j).symm)
        ((A i).trans (A j).symm).source) ∧
      ∃ c : ChartedSpace ℂ M,
        c.atlas = Set.range (fun i => (A i).symm) ∧
        (letI := c; IsManifold 𝓘(ℂ, ℂ) ω M) := by
  first
    | (revert I M U hU hne q hq hcover hchange; exact @_root_.P2M_Sol_98d3453015224dbb96ede79023221c43.solution)
    | (revert I M U hU hne q hq hcover hchange; exact no_implicit_lambda% _root_.P2M_Sol_98d3453015224dbb96ede79023221c43.solution)
    | (revert I M U hU hne q hq hcover hchange; exact _root_.P2M_Sol_98d3453015224dbb96ede79023221c43.solution)
    | (apply _root_.P2M_Sol_98d3453015224dbb96ede79023221c43.solution <;> assumption)
    | exact _root_.P2M_Sol_98d3453015224dbb96ede79023221c43.solution
    | (intros; apply _root_.P2M_Sol_98d3453015224dbb96ede79023221c43.solution <;> assumption)
