import Submission.P2M.Sol_3eb873ca2a484926be2bfb63f1a6a41c
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Card

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isOpenMap_locally_injective_of_fiber_ncard_max {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    (f : E → X) (hf : Continuous f) (hopen : IsOpenMap f)
    (hfinite : ∀ y : X, (f ⁻¹' {y}).Finite) (y : X)
    (hmax : ∀ᶠ z in 𝓝 y, (f ⁻¹' {z}).ncard ≤ (f ⁻¹' {y}).ncard) :
    ∀ x ∈ f ⁻¹' {y}, ∃ U ∈ 𝓝 x, InjOn f U := by
  first
    | (revert E X f hf hopen hfinite y hmax; exact @_root_.P2M_Sol_3eb873ca2a484926be2bfb63f1a6a41c.solution)
    | (revert E X f hf hopen hfinite y hmax; exact no_implicit_lambda% _root_.P2M_Sol_3eb873ca2a484926be2bfb63f1a6a41c.solution)
    | (revert E X f hf hopen hfinite y hmax; exact _root_.P2M_Sol_3eb873ca2a484926be2bfb63f1a6a41c.solution)
    | (apply _root_.P2M_Sol_3eb873ca2a484926be2bfb63f1a6a41c.solution <;> assumption)
    | exact _root_.P2M_Sol_3eb873ca2a484926be2bfb63f1a6a41c.solution
    | (intros; apply _root_.P2M_Sol_3eb873ca2a484926be2bfb63f1a6a41c.solution <;> assumption)
