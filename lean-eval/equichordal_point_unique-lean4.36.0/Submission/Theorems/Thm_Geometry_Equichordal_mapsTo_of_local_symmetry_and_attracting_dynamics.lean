import Submission.P2M.Sol_22ffc5cff40f49b78fb880b1c38f9bb4
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Dynamics.FixedPoints.Basic

open Topology Filter Set


set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mapsTo_of_local_symmetry_and_attracting_dynamics {E : Type*} [TopologicalSpace E]
    (C : Set E) (T : C ≃ₜ C) (g σ : E → E)
    (hg : ∀ q : C, (T.symm q : E) = g q)
    (hcomm : Function.Commute σ g)
    (a b : C)
    (hlimit : ∀ q : C, q ≠ b →
      Tendsto (fun n : ℕ ↦ (T^[n]) q) atTop (𝓝 a))
    (hlocal : ∀ᶠ q in 𝓝[C] (a : E), σ q ∈ C)
    (hb : σ (b : E) ∈ C) :
    MapsTo σ C C := by
  first
    | (revert E C T g σ hg hcomm a b hlimit hlocal hb; exact @_root_.P2M_Sol_22ffc5cff40f49b78fb880b1c38f9bb4.solution)
    | (revert E C T g σ hg hcomm a b hlimit hlocal hb; exact no_implicit_lambda% _root_.P2M_Sol_22ffc5cff40f49b78fb880b1c38f9bb4.solution)
    | (revert E C T g σ hg hcomm a b hlimit hlocal hb; exact _root_.P2M_Sol_22ffc5cff40f49b78fb880b1c38f9bb4.solution)
    | (apply _root_.P2M_Sol_22ffc5cff40f49b78fb880b1c38f9bb4.solution <;> assumption)
    | exact _root_.P2M_Sol_22ffc5cff40f49b78fb880b1c38f9bb4.solution
    | (intros; apply _root_.P2M_Sol_22ffc5cff40f49b78fb880b1c38f9bb4.solution <;> assumption)
