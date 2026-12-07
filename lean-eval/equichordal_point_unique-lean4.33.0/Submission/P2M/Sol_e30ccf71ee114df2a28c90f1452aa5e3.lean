import Submission.P2M.Context_90b7ceb8807a42faa07ec26d01b43ce7
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Submission.Theorems.Thm_Geometry_Equichordal_isOpenMap_locally_injective_of_fiber_ncard_max
import Mathlib.Topology.Covering.Basic
                                                             
                                                                                       
                                      

open Geometry.Equichordal Topology Filter Set

set_option autoImplicit false

theorem _root_.P2M_Sol_e30ccf71ee114df2a28c90f1452aa5e3.solution {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    (f : E → X) (hf : Continuous f) (hopen : IsOpenMap f) (hclosed : IsClosedMap f)
    (hfinite : ∀ y : X, (f ⁻¹' {y}).Finite) (y : X) :
    y ∉ branchLocus f ↔ ∀ᶠ z in 𝓝 y, (f ⁻¹' {z}).ncard = (f ⁻¹' {y}).ncard := by
  constructor
  · intro hy
    have hlocal : IsLocalHomeomorphOn f (f ⁻¹' {y}) := by
      apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
      intro x hx
      have hxR : x ∉ ramificationLocus f := fun h => hy ⟨x, h, hx⟩
      have hxinj : ∃ U ∈ 𝓝 x, InjOn f U := by
        simpa only [ramificationLocus, mem_ofPred_eq, not_not] using hxR
      obtain ⟨U, hU, hUinj⟩ := hxinj
      obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
      refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
      exact IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hf.comp continuous_subtype_val) ((hUinj.mono hVU).injective)
        (hopen.comp hVopen.isOpenMap_subtype_val)
    have hcover : IsCoveringMapOn f {y} :=
      hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ => hfinite z) hlocal
    obtain ⟨hdiscrete, U, hyU, hUopen, hpreopen, H, hH⟩ := hcover y rfl
    filter_upwards [hUopen.mem_nhds hyU] with z hz
    have he : IsEvenlyCovered f z (f ⁻¹' {y}) :=
      ⟨hdiscrete, U, hz, hUopen, hpreopen, H, hH⟩
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr he.fiberHomeomorph.toEquiv.symm
  · intro h
    rintro ⟨x, hx, hfx⟩
    exact hx (isOpenMap_locally_injective_of_fiber_ncard_max f hf hopen hfinite y
      (h.mono fun _ h => h.le) x hfx)

