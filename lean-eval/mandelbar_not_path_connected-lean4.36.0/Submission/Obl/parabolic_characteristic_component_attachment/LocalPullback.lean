import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Basin
import Submission.Obl.parabolic_basin_boundary_unbranched

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Pulling connected attachment through a local inverse

The inverse image of a connected approach region stays in one basin component
once it meets that component. This justifies the basin membership of the
lifted region; smallness of the ambient inverse branch alone does not do so.
-/

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- Connected open approach regions absorbing the smaller intersections. -/
def LocallyAttached (U : Set ℂ) (x : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℂ,
    IsOpen V ∧ IsConnected V ∧ V ⊆ U ∩ ball x r ∧ U ∩ ball x δ ⊆ V

/-- Local attachment pulls back through a local homeomorphism when its inverse
preserves the ambient basin and its forward map preserves the component. -/
theorem locallyAttached_of_local_inverse {S U : Set ℂ} {a x : ℂ}
    (hU : U = connectedComponentIn S a) (hxU : x ∈ closure U)
    (e : OpenPartialHomeomorph ℂ ℂ) (hx : x ∈ e.source)
    (hforward : ∀ w ∈ e.source ∩ U, e w ∈ U)
    (hbackward : ∀ w ∈ e.target ∩ U, e.symm w ∈ S)
    (hattach : LocallyAttached U (e x)) : LocallyAttached U x := by
  intro r hr
  have ht : e.target ∩ (fun w => e.symm w) ⁻¹' ball x r ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.tendsto_symm hx).eventually (ball_mem_nhds x hr))
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨δ, hδ, V, hVo, hVc, hVsub, hVabs⟩ := hattach η hη
  have hVt : V ⊆ e.target := fun w hw => (hηsub (hVsub hw).2).1
  have hs : e.source ∩ (fun w => e w) ⁻¹' ball (e x) δ ∈ 𝓝 x :=
    inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx).eventually (ball_mem_nhds (e x) hδ))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hs
  let W : Set ℂ := e.symm '' V
  have hWc : IsConnected W := hVc.image e.symm (e.symm.continuousOn.mono hVt)
  have hWS : W ⊆ S := by
    rintro w ⟨v, hv, rfl⟩
    exact hbackward v ⟨hVt hv, (hVsub hv).1⟩
  obtain ⟨w, hwρ, hwU⟩ := mem_closure_iff_nhds.mp hxU _ (ball_mem_nhds x hρ)
  have hwsource : w ∈ e.source := (hρsub hwρ).1
  have hwV : e w ∈ V := hVabs ⟨hforward w ⟨hwsource, hwU⟩, (hρsub hwρ).2⟩
  have hwW : w ∈ W := ⟨e w, hwV, e.left_inv hwsource⟩
  have hWU : W ⊆ U := by
    have hwcomp : w ∈ connectedComponentIn S a := hU ▸ hwU
    rw [hU, connectedComponentIn_eq hwcomp]
    exact hWc.isPreconnected.subset_connectedComponentIn hwW hWS
  refine ⟨ρ, hρ, W, e.isOpen_image_symm_of_subset_target hVo hVt, hWc, ?_, ?_⟩
  · rintro v ⟨w, hw, rfl⟩
    exact ⟨hWU ⟨w, hw, rfl⟩, (hηsub (hVsub hw).2).2⟩
  · intro v hv
    have hvsource : v ∈ e.source := (hρsub hv.2).1
    exact ⟨e v, hVabs ⟨hforward v ⟨hvsource, hv.1⟩, (hρsub hv.2).2⟩,
      e.left_inv hvsource⟩

/-- A noncritical holomorphic map transfers attachment to its local preimage
in any forward invariant basin component. -/
theorem locallyAttached_of_holomorphic {S U : Set ℂ} {a x : ℂ} {F : ℂ → ℂ}
    (hU : U = connectedComponentIn S a) (hxU : x ∈ closure U)
    (hFa : AnalyticAt ℂ F x) (hFd : deriv F x ≠ 0)
    (hforward : MapsTo F U U) (hbackward : F ⁻¹' U ⊆ S)
    (hattach : LocallyAttached U (F x)) : LocallyAttached U x := by
  let h := hFa.hasStrictDerivAt.hasStrictFDerivAt_equiv hFd
  let e : OpenPartialHomeomorph ℂ ℂ := h.toOpenPartialHomeomorph F
  have hx : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have he : (e : ℂ → ℂ) = F := h.toOpenPartialHomeomorph_coe
  apply locallyAttached_of_local_inverse hU hxU e hx
  · intro w hw
    rw [he]
    exact hforward hw.2
  · intro w hw
    apply hbackward
    change F (e.symm w) ∈ U
    rw [← he, e.right_inv hw.1]
    exact hw.2
  · simpa only [he] using hattach

open parabolic_characteristic_component_properties

/-- Attachment at a forward boundary iterate implies attachment at its original
point. The canonical basin equality supplies backward membership, while the
accepted boundary theorem supplies the nonvanishing derivative. -/
theorem return_locallyAttached_of_iterate {c z x : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hmap : MapsTo (returnMap c) U U) (hx : x ∈ frontier U)
    (n : ℕ) (hattach : LocallyAttached U ((returnMap c)^[n] x)) :
    LocallyAttached U x := by
  apply locallyAttached_of_holomorphic hU hx.1
    (((differentiable_returnMap c).iterate n).analyticAt x) _
    (hmap.iterate n) _ hattach
  · rw [returnMap_iterate]
    exact parabolic_basin_boundary_unbranched.deriv_iterate_ne_zero
      (c := c) (z := z) (U := U)
      (by simpa only [basin_returnMap, parabolic_basin_boundary_unbranched.returnBasin] using hU)
      hc hx n
  · intro w hw
    exact mem_interior_basin_of_iterate (continuous_returnMap c) n
      (connectedComponentIn_subset _ _ (hU ▸ hw))

/-- Failure of attachment persists along the forward boundary orbit. -/
theorem return_mapsTo_nonattachment_frontier {c z : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hmap : MapsTo (returnMap c) U U) (n : ℕ) :
    MapsTo ((returnMap c)^[n])
      {x : ℂ | x ∈ frontier U ∧ ¬ LocallyAttached U x}
      {x : ℂ | x ∈ frontier U ∧ ¬ LocallyAttached U x} := by
  have hU' : U = connectedComponentIn
      (interior (parabolic_basin_boundary_unbranched.returnBasin c z)) c := by
    simpa only [basin_returnMap, parabolic_basin_boundary_unbranched.returnBasin] using hU
  have hf := parabolic_basin_boundary_unbranched.mapsTo_frontier hU' hmap
  intro x hx
  exact ⟨hf.iterate n hx.1, fun h => hx.2
    (return_locallyAttached_of_iterate hU hc hmap hx.1 n h)⟩

end Submission.Obl.parabolic_characteristic_component_attachment
