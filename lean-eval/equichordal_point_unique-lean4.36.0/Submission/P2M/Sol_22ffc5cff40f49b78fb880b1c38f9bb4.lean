import Submission.P2M.Context_16154e40f1264a59aba8275d6c37fa95
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Dynamics.FixedPoints.Basic
                                         
                                  
                                         

open Topology Filter Set

theorem _root_.P2M_Sol_22ffc5cff40f49b78fb880b1c38f9bb4.solution {E : Type*} [TopologicalSpace E]
    (C : Set E) (T : C ≃ₜ C) (g σ : E → E)
    (hg : ∀ q : C, (T.symm q : E) = g q)
    (hcomm : Function.Commute σ g)
    (a b : C)
    (hlimit : ∀ q : C, q ≠ b →
      Tendsto (fun n : ℕ ↦ (T^[n]) q) atTop (𝓝 a))
    (hlocal : ∀ᶠ q in 𝓝[C] (a : E), σ q ∈ C)
    (hb : σ (b : E) ∈ C) :
    MapsTo σ C C := by
  -- Preservation at the next iterate pulls back through the inverse map.
  have hback (q : C) (hq : σ (T q : E) ∈ C) : σ (q : E) ∈ C := by
    let r : C := ⟨σ (T q : E), hq⟩
    have heq : (T.symm r : E) = σ (q : E) := by
      rw [hg]
      change g (σ (T q : E)) = σ (q : E)
      rw [← hcomm (T q : E), ← hg, T.symm_apply_apply]
    rw [← heq]
    exact (T.symm r).2
  have hbackIter : ∀ n : ℕ, ∀ q : C,
      σ ((T^[n]) q : E) ∈ C → σ (q : E) ∈ C := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      apply hback q
      apply ih (T q)
      simpa only [Function.iterate_succ_apply] using hq
  intro p hp
  let q : C := ⟨p, hp⟩
  by_cases hqb : q = b
  · have hv := congrArg Subtype.val hqb
    change p = (b : E) at hv
    simpa only [hv] using hb
  · have hlocal' : ∀ᶠ r : C in 𝓝 a, σ (r : E) ∈ C := by
      rwa [← map_nhds_subtype_val a, Filter.eventually_map] at hlocal
    obtain ⟨n, hn⟩ := ((hlimit q hqb).eventually hlocal').exists
    exact hbackIter n q hn

