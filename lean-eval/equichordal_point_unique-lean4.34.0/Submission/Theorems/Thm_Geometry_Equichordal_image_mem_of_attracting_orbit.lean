import Submission.P2M.Sol_344eda8b5a114e6eae84af31ec677813
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Dynamics.FixedPoints.Basic

open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.image_mem_of_attracting_orbit {X : Type*} [TopologicalSpace X]
    {C : Set X} (T S : C ≃ₜ C) (R : X → X)
    (hrel : ∀ y : C, ∀ hy : R y.1 ∈ C,
      (S ⟨R y.1, hy⟩).1 = R (T.symm y).1)
    {p : X} (hlocal : ∀ᶠ y in 𝓝[C] p, R y ∈ C)
    (x : C)
    (hx : Tendsto (fun n : ℕ => ((T^[n]) x).1) atTop (𝓝 p)) :
    R x.1 ∈ C := by
  first
    | (revert X C T S R hrel p hlocal x hx; exact @_root_.P2M_Sol_344eda8b5a114e6eae84af31ec677813.solution)
    | (revert X C T S R hrel p hlocal x hx; exact no_implicit_lambda% _root_.P2M_Sol_344eda8b5a114e6eae84af31ec677813.solution)
    | (revert X C T S R hrel p hlocal x hx; exact _root_.P2M_Sol_344eda8b5a114e6eae84af31ec677813.solution)
    | (apply _root_.P2M_Sol_344eda8b5a114e6eae84af31ec677813.solution <;> assumption)
    | exact _root_.P2M_Sol_344eda8b5a114e6eae84af31ec677813.solution
    | (intros; apply _root_.P2M_Sol_344eda8b5a114e6eae84af31ec677813.solution <;> assumption)
