import Submission.P2M.Sol_32933b1eb3784530b8f4d43e17df6b73
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveDivisors
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios

open Geometry.Equichordal Filter Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.projectiveHomogeneousZeroLocus_local_equations {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (n d : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ)
    (hF : ∀ v ≠ 0, AnalyticAt ℂ F v)
    (hhom : ∀ (c : ℂ) (v : Fin (n + 1) → ℂ), c ≠ 0 → F (c • v) = c ^ d * F v)
    (p : M → CP n) (hp : HasLocalHolomorphicProjectiveLifts n p) :
    (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
      projectivizeVector n v hv ∈ projectiveHomogeneousZeroLocus n F ↔ F v = 0) ∧
    (∀ x : M, ∃ f : ℂ → ℂ,
      AnalyticAt ℂ f ((chartAt ℂ x) x) ∧
      ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
        p ((chartAt ℂ x).symm z) ∈ projectiveHomogeneousZeroLocus n F ↔ f z = 0) := by
  first
    | (revert M n d F hF hhom p hp; exact @_root_.P2M_Sol_32933b1eb3784530b8f4d43e17df6b73.solution)
    | (revert M n d F hF hhom p hp; exact no_implicit_lambda% _root_.P2M_Sol_32933b1eb3784530b8f4d43e17df6b73.solution)
    | (revert M n d F hF hhom p hp; exact _root_.P2M_Sol_32933b1eb3784530b8f4d43e17df6b73.solution)
    | (apply _root_.P2M_Sol_32933b1eb3784530b8f4d43e17df6b73.solution <;> assumption)
    | exact _root_.P2M_Sol_32933b1eb3784530b8f4d43e17df6b73.solution
    | (intros; apply _root_.P2M_Sol_32933b1eb3784530b8f4d43e17df6b73.solution <;> assumption)
