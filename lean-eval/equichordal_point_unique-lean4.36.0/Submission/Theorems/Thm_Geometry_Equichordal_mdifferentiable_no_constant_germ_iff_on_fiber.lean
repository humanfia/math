import Submission.P2M.Sol_3eceb541b7334111bcc55464d4535822
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.ContMDiff.Basic

open Filter Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_no_constant_germ_iff_on_fiber {M N B : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace B]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (b : B) (c : N) :
    (∀ x : M, ¬ ∀ᶠ t in 𝓝 x, f t = c) ↔
      ∀ x : M, q x = b → ¬ ∀ᶠ t in 𝓝 x, f t = c := by
  first
    | (revert M N B q hclosed hopen f hf b c; exact @_root_.P2M_Sol_3eceb541b7334111bcc55464d4535822.solution)
    | (revert M N B q hclosed hopen f hf b c; exact no_implicit_lambda% _root_.P2M_Sol_3eceb541b7334111bcc55464d4535822.solution)
    | (revert M N B q hclosed hopen f hf b c; exact _root_.P2M_Sol_3eceb541b7334111bcc55464d4535822.solution)
    | (apply _root_.P2M_Sol_3eceb541b7334111bcc55464d4535822.solution <;> assumption)
    | exact _root_.P2M_Sol_3eceb541b7334111bcc55464d4535822.solution
    | (intros; apply _root_.P2M_Sol_3eceb541b7334111bcc55464d4535822.solution <;> assumption)
