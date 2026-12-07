import Submission.P2M.Context_d1cd97ecbf1c407ca7dd42a0268095ca
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Parity
                                           
                                     
                                  

open Topology Filter

theorem _root_.P2M_Sol_7adde9f3b10140eabd93c5ff764220dc.solution {X : Type*} [TopologicalSpace X]
    (H T : X → X) (p a : X) (hcontinuous : ContinuousAt H a)
    (hsquare : ∀ x, H (H x) = T x) (hfix : H a = a)
    (hlimit : Tendsto (fun n : ℕ => (T^[n]) p) atTop (nhds a)) :
    Tendsto (fun n : ℕ => (H^[n]) p) atTop (nhds a) := by
  have heven : ∀ k : ℕ, (H^[2 * k]) p = (T^[k]) p := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        calc
          (H^[2 * (k + 1)]) p = H (H ((H^[2 * k]) p)) := by
            rw [show 2 * (k + 1) = (2 * k) + 1 + 1 by omega,
              Function.iterate_succ_apply', Function.iterate_succ_apply']
          _ = T ((H^[2 * k]) p) := hsquare _
          _ = T ((T^[k]) p) := congrArg T ih
          _ = (T^[k + 1]) p := by rw [Function.iterate_succ_apply']
  have hodd : ∀ k : ℕ, (H^[2 * k + 1]) p = H ((T^[k]) p) := by
    intro k
    rw [Function.iterate_succ_apply', heven]
  have hoddLimit : Tendsto (fun k : ℕ => H ((T^[k]) p))
      atTop (nhds a) := by
    have h := hcontinuous.tendsto.comp hlimit
    rwa [hfix] at h
  rw [tendsto_def]
  intro s hs
  have hboth := (hlimit.eventually hs).and (hoddLimit.eventually hs)
  rw [eventually_atTop] at hboth
  change ∀ᶠ n : ℕ in atTop, (H^[n]) p ∈ s
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := hboth
  refine ⟨2 * N, ?_⟩
  intro n hn
  rcases n.even_or_odd' with ⟨k, hk | hk⟩
  · subst n
    rw [heven]
    exact (hN k (by omega)).1
  · subst n
    rw [hodd]
    exact (hN k (by omega)).2

