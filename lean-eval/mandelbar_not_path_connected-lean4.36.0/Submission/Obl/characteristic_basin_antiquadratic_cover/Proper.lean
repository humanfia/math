import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Dynamics
import Submission.Obl.parabolic_characteristic_component_properties.ComponentCover
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

open parabolic_characteristic_component_properties

/-- A finite closed map is proper on a component that is closed in its preimage. -/
theorem proper_component {F : ℂ → ℂ} {S : Set ℂ} {a : ℂ}
    (ha : a ∈ S) (hF : Continuous F) (hc : IsClosedMap F)
    (hfin : ∀ y : ℂ, (F ⁻¹' {y}).Finite) (hback : F ⁻¹' S ⊆ S)
    (hm : MapsTo F (connectedComponentIn S a) (connectedComponentIn S a)) :
    IsProperMap (fun w : connectedComponentIn S a =>
      (⟨F w, hm w.property⟩ : connectedComponentIn S a)) := by
  let U := connectedComponentIn S a
  have hsub : U ⊆ F ⁻¹' U := hm
  have hclosed : IsClosed ((Subtype.val : (F ⁻¹' U) → ℂ) ⁻¹' U) :=
    isClosed_restrict_component ha fun w hw =>
      @hback w ((connectedComponentIn_subset S a) (show F w ∈ U from hw))
  have hi : IsClosedMap (inclusion hsub) :=
    (Topology.IsClosedEmbedding.inclusion hsub hclosed).isClosedMap
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨(hF.comp continuous_subtype_val).subtype_mk _,
    (hc.restrictPreimage U).comp hi, ?_⟩
  intro y
  apply Set.Finite.isCompact
  apply (hfin (y : ℂ)).of_injOn (f := fun w : U => (w : ℂ))
  · intro w hw
    exact congrArg Subtype.val hw
  · exact Subtype.val_injective.injOn

/-- Openness and properness force a nonempty invariant component to map onto itself. -/
theorem surjective_component {F : ℂ → ℂ} {S : Set ℂ} {a : ℂ}
    (hS : IsOpen S) (ha : a ∈ S) (ho : IsOpenMap F)
    (hm : MapsTo F (connectedComponentIn S a) (connectedComponentIn S a))
    (hp : IsProperMap (fun w : connectedComponentIn S a =>
      (⟨F w, hm w.property⟩ : connectedComponentIn S a))) :
    SurjOn F (connectedComponentIn S a) (connectedComponentIn S a) := by
  let U := connectedComponentIn S a
  let G : U → U := fun w => ⟨F w, hm w.property⟩
  have hUc : IsConnected U := ⟨⟨a, mem_connectedComponentIn ha⟩,
    isPreconnected_connectedComponentIn⟩
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hUc
  have hGo : IsOpenMap G :=
    (ho.comp hS.connectedComponentIn.isOpenMap_subtype_val).codRestrict _
  have hr : Set.range G = univ :=
    (show IsClopen (Set.range G) from ⟨hp.isClosedMap.isClosed_range, hGo.isOpen_range⟩).eq_univ
      (Set.range_nonempty G)
  intro y hy
  obtain ⟨w, hw⟩ := (Set.range_eq_univ.mp hr) (⟨y, hy⟩ : U)
  exact ⟨w, w.property, congrArg Subtype.val hw⟩

theorem firstReturn_preimage_basin {c z : ℂ} (hz : (Tantibar c)^[5] z = z) :
    ((Tantibar c)^[5]) ⁻¹' basin (returnMap c) z = basin (returnMap c) z := by
  have hm := mapsTo_basin_of_commute ((continuous_tantibar c).iterate 5)
    (Commute.iterate_iterate_self (Tantibar c) 5 10) hz
  ext w
  constructor
  · intro hw
    have hF : returnMap c w ∈ basin (returnMap c) z := by
      change (Tantibar c)^[10] w ∈ _
      rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply]
      exact hm hw
    exact (iterate_mem_basin_iff (returnMap c) z w 1).mp hF
  · exact fun hw => hm hw

theorem firstReturn_preimage_interior_basin {c z : ℂ}
    (hz : (Tantibar c)^[5] z = z) :
    ((Tantibar c)^[5]) ⁻¹' interior (basin (returnMap c) z) ⊆
      interior (basin (returnMap c) z) := by
  apply interior_maximal ?_ (isOpen_interior.preimage ((continuous_tantibar c).iterate 5))
  intro w hw
  have hh : (Tantibar c)^[5] w ∈ basin (returnMap c) z := interior_subset hw
  change w ∈ ((Tantibar c)^[5]) ⁻¹' basin (returnMap c) z at hh
  rwa [firstReturn_preimage_basin hz] at hh

/-- The odd polynomial return is closed with finite fibers. -/
theorem firstReturn_closed_finite {c z : ℂ}
    (hd : deriv ((Tantibar c)^[10]) z = 1) :
    IsClosedMap ((Tantibar c)^[5]) ∧ ∀ y : ℂ, (((Tantibar c)^[5]) ⁻¹' {y}).Finite := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  have he : (Tantibar c)^[5] = (starRingEnd ℂ) ∘ Q.eval := funext hQ
  constructor
  · rw [he]
    exact Complex.conjCLE.toHomeomorph.isClosedMap.comp Q.isClosedMap_eval
  · intro y
    have hn : Q ≠ Polynomial.C (starRingEnd ℂ y) := by
      intro h
      have hT : (Tantibar c)^[5] = fun _ => y := by
        funext w
        simp only [hQ, h, Polynomial.eval_C, Complex.conj_conj]
      have hF : (Tantibar c)^[10] = fun _ => y := by
        funext w
        rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply, hT]
      rw [hF, deriv_const] at hd
      exact zero_ne_one hd
    have hfiber : (((Tantibar c)^[5]) ⁻¹' {y}) = Q.eval ⁻¹' {starRingEnd ℂ y} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, hQ]
      constructor <;> intro h
      · simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) h
      · rw [h, Complex.conj_conj]
    rw [hfiber, Polynomial.preimage_eval_singleton hn]
    exact Polynomial.rootSet_finite _ _

end Submission.Obl.characteristic_basin_antiquadratic_cover
