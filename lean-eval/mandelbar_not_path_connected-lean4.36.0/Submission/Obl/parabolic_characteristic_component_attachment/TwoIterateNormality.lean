import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.NormalBasin

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The component in the locally bounded locus of the holomorphic second iterate

The ten-step basin bounds every intermediate iterate as well. Thus its
component is a connected component of the locally bounded locus for the
quartic second iterate, and its frontier is disjoint from that locus.
-/

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- Every phase of a convergent return orbit lies in the basin of the
corresponding phase of the limit cycle. -/
theorem iterate_mem_phase_basin (c z w : ℂ)
    (hw : w ∈ parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) z) (n : ℕ) :
    (Tantibar c)^[n] w ∈ parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) ((Tantibar c)^[n] z) := by
  have ht := (((parabolic_characteristic_component_properties.continuous_tantibar c).iterate n).tendsto z).comp hw
  refine ht.congr fun k => ?_
  simp only [Function.comp_apply, parabolic_characteristic_component_properties.returnMap_iterate]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

/-- The escape bound holds at every time on the closure of a return-basin
component, including the intermediate antiholomorphic iterates. -/
theorem norm_tantibar_iterate_le_on_closure (c z a : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (n : ℕ) {w : ℂ} (hw : w ∈ closure U) : ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2 := by
  apply closure_minimal (s := U) _
    (isClosed_le (((parabolic_characteristic_component_properties.continuous_tantibar c).iterate n).norm)
      continuous_const) hw
  intro x hx
  exact parabolic_characteristic_component_properties.norm_le_of_mem_basin
    (iterate_mem_phase_basin c z x
      (interior_subset (connectedComponentIn_subset _ _ (hU ▸ hx))) n)

/-- The locally bounded locus of the holomorphic second-iterate family. -/
def twoIterateNormalitySet (c : ℂ) : Set ℂ :=
  {w | ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧
    UniformlyBoundedOn (fun n : ℕ => (Tantibar c)^[2 * n]) V}

lemma isOpen_twoIterateNormalitySet (c : ℂ) : IsOpen (twoIterateNormalitySet c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro w ⟨V, hVo, hwV, hb⟩
  exact mem_of_superset (hVo.mem_nhds hwV) (fun x hx => ⟨V, hVo, hx, hb⟩)

lemma basin_component_subset_twoIterateNormalitySet (c z a : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a) :
    U ⊆ twoIterateNormalitySet c := by
  intro w hw
  refine ⟨U, hU ▸ isOpen_interior.connectedComponentIn, hw, ?_⟩
  intro K hK
  refine ⟨closedBall 0 (‖c‖ + 2), isCompact_closedBall _ _, ?_⟩
  intro n x hx
  exact mem_closedBall_zero_iff.mpr
    (norm_tantibar_iterate_le_on_closure c z a hU (2 * n) (subset_closure (hK.1 hx)))

/-- Passing to every fifth member of the second-iterate family gives the
return family. Local boundedness is preserved under this passage. -/
lemma return_uniformlyBoundedOn_of_twoIterates (c : ℂ) {V : Set ℂ}
    (hb : UniformlyBoundedOn (fun n : ℕ => (Tantibar c)^[2 * n]) V) :
    UniformlyBoundedOn
      (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[n]) V := by
  intro K hK
  obtain ⟨Q, hQc, hQ⟩ := hb K hK
  refine ⟨Q, hQc, fun n => ?_⟩
  simpa only [parabolic_characteristic_component_properties.returnMap_iterate,
    show 2 * (5 * n) = 10 * n by omega] using hQ (5 * n)

/-- A boundary point of the return-basin component is outside the locally
bounded locus of the quartic second iterate. -/
theorem frontier_disjoint_twoIterateNormalitySet (c z a : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a) :
    Disjoint (frontier U) (twoIterateNormalitySet c) := by
  rw [disjoint_left]
  rintro x hx ⟨V, hVo, hxV, hb⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hxV)
  apply not_uniformlyBoundedOn_frontier_ball c z a hU hx hr
  apply return_uniformlyBoundedOn_of_twoIterates
  intro K hK
  exact hb K ⟨hK.1.trans hball, hK.2⟩

/-- The canonical return-basin component is exactly the connected component
of the locally bounded second-iterate locus containing its base point. -/
theorem basin_component_eq_twoIterateNormality_component (c z a : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (ha : a ∈ U) : U = connectedComponentIn (twoIterateNormalitySet c) a := by
  have hUA := basin_component_subset_twoIterateNormalitySet c z a hU
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have hUc : IsPreconnected U := hU ▸ isPreconnected_connectedComponentIn
  apply Subset.antisymm (hUc.subset_connectedComponentIn ha hUA)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
    ⟨a, mem_connectedComponentIn (hUA ha), ha⟩
  intro w hw
  by_contra hn
  have hwf : w ∈ frontier U := ⟨hw.1, by simpa only [hUo.interior_eq] using hn⟩
  exact disjoint_left.mp (frontier_disjoint_twoIterateNormalitySet c z a hU) hwf
    (connectedComponentIn_subset _ _ hw.2)

end Submission.Obl.parabolic_characteristic_component_attachment
