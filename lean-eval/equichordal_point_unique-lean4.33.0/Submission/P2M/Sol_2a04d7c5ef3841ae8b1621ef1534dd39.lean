import Submission.P2M.Context_dc678875efd24fdc8a5157323c110505
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Set.Card
                                      
                                             
                            

open Topology Filter Set

set_option autoImplicit false

theorem _root_.P2M_Sol_2a04d7c5ef3841ae8b1621ef1534dd39.solution {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (f : E → X) (s : Set X) (hf : IsCoveringMapOn f s) :
    IsLocallyConstant (fun x : s => (f ⁻¹' {x.1}).ncard) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨hdiscrete, U, hxU, hUopen, hpreopen, H, hH⟩ := hf x.1 x.2
  have hU : ∀ᶠ y : s in 𝓝 x, y.1 ∈ U :=
    continuous_subtype_val.continuousAt (hUopen.mem_nhds hxU)
  filter_upwards [hU] with y hy
  have he : IsEvenlyCovered f y.1 (f ⁻¹' {x.1}) :=
    ⟨hdiscrete, U, hy, hUopen, hpreopen, H, hH⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr he.fiberHomeomorph.toEquiv.symm

