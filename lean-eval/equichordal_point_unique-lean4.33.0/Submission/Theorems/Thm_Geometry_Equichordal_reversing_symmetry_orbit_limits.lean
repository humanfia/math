import Submission.P2M.Sol_bcc4f7077d294582a78c7288b82b9533
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Logic.Function.Iterate

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reversing_symmetry_orbit_limits {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (T : C ≃ₜ C) (R : X → X) (hR : Continuous R)
    (hreverse : ∀ (q : C) (hq : R q.1 ∈ C),
      (T ⟨R q.1, hq⟩).1 = R (T.symm q).1)
    (p q : C) (hpq : p.1 = R q.1) (a b : X)
    (hforward : Tendsto (fun n : ℕ => ((T^[n]) p).1) atTop (𝓝 a))
    (hbackward : Tendsto (fun n : ℕ => ((T.symm^[n]) q).1) atTop (𝓝 b)) :
    a = R b := by
  first
    | (revert X C T R hR hreverse p q hpq a b hforward hbackward; exact @_root_.P2M_Sol_bcc4f7077d294582a78c7288b82b9533.solution)
    | (revert X C T R hR hreverse p q hpq a b hforward hbackward; exact no_implicit_lambda% _root_.P2M_Sol_bcc4f7077d294582a78c7288b82b9533.solution)
    | (revert X C T R hR hreverse p q hpq a b hforward hbackward; exact _root_.P2M_Sol_bcc4f7077d294582a78c7288b82b9533.solution)
    | (apply _root_.P2M_Sol_bcc4f7077d294582a78c7288b82b9533.solution <;> assumption)
    | exact _root_.P2M_Sol_bcc4f7077d294582a78c7288b82b9533.solution
    | (intros; apply _root_.P2M_Sol_bcc4f7077d294582a78c7288b82b9533.solution <;> assumption)
