import Submission.P2M.Context_ec1b171763bc45bcbf21daf7b741f287
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Logic.Function.Iterate
                                       
                                            
                                     

open Topology Filter Set

theorem _root_.P2M_Sol_bcc4f7077d294582a78c7288b82b9533.solution {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (T : C ≃ₜ C) (R : X → X) (hR : Continuous R)
    (hreverse : ∀ (q : C) (hq : R q.1 ∈ C),
      (T ⟨R q.1, hq⟩).1 = R (T.symm q).1)
    (p q : C) (hpq : p.1 = R q.1) (a b : X)
    (hforward : Tendsto (fun n : ℕ => ((T^[n]) p).1) atTop (𝓝 a))
    (hbackward : Tendsto (fun n : ℕ => ((T.symm^[n]) q).1) atTop (𝓝 b)) :
    a = R b := by
  have horbit : ∀ n : ℕ,
      ((T^[n]) p).1 = R (((T.symm^[n]) q).1) := by
    intro n
    induction n with
    | zero => exact hpq
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        let z : C := (T.symm^[n]) q
        have hRz : R z.1 ∈ C := by
          rw [← ih]
          exact ((T^[n]) p).2
        have hpz : (T^[n]) p = ⟨R z.1, hRz⟩ := Subtype.ext ih
        rw [hpz]
        exact hreverse z hRz
  have hlimit : Tendsto (fun n : ℕ => R (((T.symm^[n]) q).1))
      atTop (𝓝 (R b)) := hR.continuousAt.tendsto.comp hbackward
  exact tendsto_nhds_unique hforward
    (hlimit.congr' (Eventually.of_forall fun n => (horbit n).symm))

