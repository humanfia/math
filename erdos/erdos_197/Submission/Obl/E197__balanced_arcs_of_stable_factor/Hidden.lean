import Submission.Obl.E197__balanced_arcs_of_stable_factor.ArcLayers

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry
open Submission.Lib.PhaseFlows Submission.Lib.RankInheritance
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

/-- A flow invisible to the arc character preserves the entire projected colour
and rank law, including along all limits of its projected translations. -/
theorem invariant_hidden {d m : Model} {P : Law} {i : ℕ → ℕ} {c : Bool} {v : Base}
    {γ : Freq} {cut : ℝ} {u : ℝ →+ Phase} (hu : Continuous u)
    (hG : ∀ t, u t ∈ ordinaryKernel d) (hγ : ∀ t, characterValue γ (u t) = 0)
    (hν : ∀ a ∈ ordinaryKernel d, MeasurePreserving (fun z ↦ z+a) (fibre d v.2) (fibre d v.2))
    (ht : ∀ᵐ z ∂fibre d v.2, flowTest u (fun p ↦ weight d.law d.haar c (v.1,p))
      (fun p ↦ rank d c (v.1,p)) z)
    (hp : MeasurePreserving (phaseRankMap i) (colourLayer d d.law c v) (colourLayer m P c v))
    (hρ : (fun z ↦ density d.law d.haar c (v.1,z)) =ᵐ[fibre d v.2] (arcSet γ cut).indicator 1)
    (hw : (fun z ↦ weight d.law d.haar c (v.1,z)) =ᵐ[fibre d v.2] (arcSet γ cut).indicator 1)
    (hdir : ∀ᵐ z ∂fibre d v.2, 0 < weight d.law d.haar c (v.1,z) →
      (layerRanks d.law c).condKernel (v.1,z) = Measure.dirac (rank d c (v.1,z))) :
    ∀ a ∈ closure (range (project i ∘ u)),
      MeasurePreserving (shiftRank a) (colourLayer m P c v) (colourLayer m P c v) := by
  let A := arcSet γ cut
  have hA : MeasurableSet A := measurable_arcSet _ _
  let ν := (fibre d v.2).restrict A
  let R (z : Phase) := rank d c (v.1,z)
  let w (z : Phase) := weight d.law d.haar c (v.1,z)
  have hR : Measurable R := (measurable_rank _ _).comp measurable_prodMk_left
  have hwm : Measurable w := (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp measurable_prodMk_left
  have hpos : ∀ᵐ z ∂fibre d v.2, z ∈ A → 0 < w z := by
    filter_upwards [hw] with z hz ha
    change 0 < weight d.law d.haar c (v.1,z)
    rw [show weight d.law d.haar c (v.1,z) = _ from hz, indicator_of_mem ha]
    exact zero_lt_one
  have hg := graph_of_pure_layer hA hρ ((hpos.and hdir).mono fun z hz h ↦ hz.2 (hz.1 h))
  have hmap : ν.map (fun z ↦ (project i z,R z)) = colourLayer m P c v := by
    rw [← hp.map_eq,hg,Measure.map_map hp.measurable
      (show Measurable (fun z ↦ (z,rank d c (v.1,z))) from measurable_id.prodMk hR)]
    rfl
  have hpres (t : ℝ) : MeasurePreserving (fun z ↦ z+u t) ν ν := by
    have he : (fun z ↦ z + u t) ⁻¹' A = A := by
      ext z
      change characterValue γ (z+u t) ∈ circleArc cut ↔ characterValue γ z ∈ circleArc cut
      rw [characterValue_add_phase,hγ,add_zero]
    have h := (hν _ (hG t)).restrict_preimage hA
    rwa [he] at h
  apply translate_projected_graph hR hmap hpres
  exact rank_translation hwm hR u hu hpres ((ae_restrict_iff' hA).mpr hpos) (ae_restrict_of_ae ht)

theorem retained_common {m : Model} {P : Law} {c : Bool} {v : Base}
    (hpos : 0 < fibre m v.2 (jointStable m))
    (hs : ∀ᵐ z ∂fibre m v.2, z ∈ m.group ∧ project m.ordinaryCoordinate z = v.2)
    (hν : ∀ a ∈ ordinaryKernel m, MeasurePreserving (fun z ↦ z+a) (fibre m v.2) (fibre m v.2))
    (hM : ∀ a ∈ ordinaryKernel m,
      MeasurePreserving (shiftRank a) (colourLayer m P c v) (colourLayer m P c v))
    {T : Phase → ℝ} (hT : Measurable T)
    (hg : ∀ᵐ zr ∂colourLayer m P c v, zr.1 ∈ jointStable m → zr.2 = T zr.1)
    (hsnd : (colourLayer m P c v).snd =
      massKernel (projectLaw m.ordinaryCoordinate P) m.ordinaryHaar c v) :
    LayerCommon (projectLaw m.ordinaryCoordinate P) m.ordinaryHaar c v := by
  let O := projectLaw m.ordinaryCoordinate P
  by_cases hw : weight O m.ordinaryHaar c v = 0
  · exact Or.inl hw
  have hsM : ∀ᵐ zr ∂colourLayer m P c v, zr.1 ∈ m.group ∧ project m.ordinaryCoordinate zr.1 = v.2 := by
    apply ae_of_ae_map (p := fun z ↦ z ∈ m.group ∧ project m.ordinaryCoordinate z = v.2) measurable_fst.aemeasurable
    change ∀ᵐ z ∂(colourLayer m P c v).fst, _
    rw [colourLayer_fst]
    exact (withDensity_absolutelyContinuous _ _).ae_le hs
  obtain ⟨b,hb⟩ := common_of_invariant_graph (measurable_jointStable m) hpos hs hsM hν hM hT hg
  rw [hsnd,massKernel_apply] at hb
  have hρ : density O m.ordinaryHaar c v ≠ 0 := by
    apply ne_of_gt
    apply lt_min _ zero_lt_one
    apply pos_iff_ne_zero.mpr
    intro h
    apply hw
    change ((layerRanks O c).fst.rnDeriv _ v).toReal = 0
    rw [h, ENNReal.toReal_zero]
  exact Or.inr ⟨b,(Measure.ae_ennreal_smul_measure_iff hρ).mp hb⟩

end
end Submission.Obl.E197__balanced_arcs_of_stable_factor

