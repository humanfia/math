import Submission.P2M.Sol_fb6ce909f43b42f78a892d16f8b56be4
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_vector_projectivization_extension {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (n : ℕ) (H : M → Fin (n + 1) → ℂ)
    (hH : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω H)
    (hn : ∀ a, ¬ ∀ᶠ x in 𝓝 a, H x = 0) :
    ∃ C : ChartedSpace (Fin n → ℂ) (CP n), letI := C;
      IsManifold 𝓘(ℂ, Fin n → ℂ) ω (CP n) ∧ ∃ p : M → CP n,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) ω p ∧
        HasLocalHolomorphicProjectiveLifts n p ∧
        (∀ x (hx : H x ≠ 0), p x = projectivizeVector n (H x) hx) ∧
        ∀ q : M → CP n, Continuous q →
          (∀ x (hx : H x ≠ 0), q x = projectivizeVector n (H x) hx) → q = p := by
  first
    | (revert M n H hH hn; exact @_root_.P2M_Sol_fb6ce909f43b42f78a892d16f8b56be4.solution)
    | (revert M n H hH hn; exact no_implicit_lambda% _root_.P2M_Sol_fb6ce909f43b42f78a892d16f8b56be4.solution)
    | (revert M n H hH hn; exact _root_.P2M_Sol_fb6ce909f43b42f78a892d16f8b56be4.solution)
    | (apply _root_.P2M_Sol_fb6ce909f43b42f78a892d16f8b56be4.solution <;> assumption)
    | exact _root_.P2M_Sol_fb6ce909f43b42f78a892d16f8b56be4.solution
    | (intros; apply _root_.P2M_Sol_fb6ce909f43b42f78a892d16f8b56be4.solution <;> assumption)
