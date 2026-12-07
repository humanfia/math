-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Counts/HandleCount.lean.
-- Adapted from o108/x0243, HandleCount.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.HandleIncidence
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.ComponentCount

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts

open Function Set Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk (disk_iff_dist planeDist)

noncomputable section

variable {d : ℕ} (B : Presentation d)

def diskBandPair : ClosedPair (domain d) where
  A := Subtype.val ⁻¹' ⋃ i, diskSet B i
  B := Subtype.val ⁻¹' ⋃ j, bandSet B j
  closedA := (isClosed_iUnion_of_finite (diskSet_closed B)).preimage continuous_subtype_val
  closedB := (isClosed_iUnion_of_finite (bandSet_closed B)).preimage continuous_subtype_val
  cover := eq_univ_of_forall fun x => by
    obtain ⟨i | j,h⟩ := mem_iUnion.mp (show x.val ∈ ⋃ k, piece B k from (pieces_cover B).symm ▸ x.property)
    · exact Or.inl (mem_iUnion_of_mem i h)
    · exact Or.inr (mem_iUnion_of_mem j h)

private theorem disk_contractible : ContractibleSpace ↥disk2 := by
  have hd : disk2 = Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 1 := by
    ext x
    rw [disk_iff_dist]
    simp [planeDist,Metric.mem_closedBall]
  apply Convex.contractibleSpace (s := disk2)
  · rw [hd]
    exact (convex_closedBall (0 : ℂ) 1).linear_preimage Complex.equivRealProdCLM.symm.toLinearMap
  · exact ⟨(0,0), by change (0:ℝ)^2+0^2≤1; norm_num⟩

private theorem strip_contractible : ContractibleSpace ↥strip :=
  ((convex_Icc ..).prod (convex_Icc ..)).contractibleSpace ⟨(0,0),by simp [strip]⟩

private def diskCharts : (Σ _ : Fin B.disks, ↥disk2) ≃ₜ (diskBandPair B).A := by
  let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp Submission.Lib.SliceHandle.disk2_compact
  let f (p : Σ _ : Fin B.disks, ↥disk2) := B.disk p.1 p.2
  apply chartsOn _ f (continuous_sigma_iff.mpr fun i => (B.disk i).continuous)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e := B.embeddedDisks (a₁ := (i,x)) (a₂ := (j,y)) (congrArg B.spatial h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · rintro ⟨i,x⟩
    exact pieces_cover B ▸ mem_iUnion_of_mem (.inl i) ⟨x,rfl⟩
  · intro p
    change (p.val ∈ ⋃ i, diskSet B i) ↔ _
    simp [f,diskSet,range_sigma_eq_iUnion_range]

private def bandCharts : (Σ _ : Fin B.bands, ↥strip) ≃ₜ (diskBandPair B).B := by
  let _ : CompactSpace ↥strip := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f (p : Σ _ : Fin B.bands, ↥strip) := B.band p.1 p.2
  apply chartsOn _ f (continuous_sigma_iff.mpr fun j => (B.bandSmooth j).continuous.comp continuous_subtype_val)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e := band_injective B (a₁ := (i,x)) (a₂ := (j,y)) h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · rintro ⟨j,x⟩
    exact (B.bandLocation j x x.property).1
  · intro p
    change (p.val ∈ ⋃ j, bandSet B j) ↔ _
    simp [f,bandSet,range_sigma_eq_iUnion_range,image_eq_range]

private def endValue (s : Bool) : ℝ := if s then 1 else 0

private def footParam (s : Bool) (t : unitInterval) : ↥strip :=
  ⟨(endValue s,t.val),⟨by cases s <;> norm_num [endValue],t.property⟩⟩

private def footCharts : (Σ _ : Fin B.bands × Bool, ↥unitInterval) ≃ₜ (diskBandPair B).overlap := by
  let f (p : Σ _ : Fin B.bands × Bool, ↥unitInterval) := B.band p.1.1 (footParam p.1.2 p.2)
  have inFoot (j : Fin B.bands) (s : Bool) (t : unitInterval) : f ⟨(j,s),t⟩ ∈ foot B j s :=
    ⟨t.val,t.property,rfl⟩
  have cont : Continuous f := continuous_sigma_iff.mpr fun p => by
    change Continuous (fun t : unitInterval => B.band p.1 (endValue p.2,t.val))
    exact (B.bandSmooth p.1).continuous.comp (continuous_const.prodMk continuous_subtype_val)
  apply chartsOn _ f cont
  · rintro ⟨⟨i,s⟩,t⟩ ⟨⟨j,b⟩,u⟩ h
    have e := band_injective B (a₁ := (i,footParam s t)) (a₂ := (j,footParam b u)) h
    have ie : i = j := congrArg Prod.fst e
    have se : endValue s = endValue b := congrArg (fun v : Fin B.bands × ↥strip => v.2.val.1) e
    have te : t.val = u.val := congrArg (fun v : Fin B.bands × ↥strip => v.2.val.2) e
    have sb : s = b := by cases s <;> cases b <;> simp_all [endValue]
    cases ie; cases sb; cases Subtype.ext te
    rfl
  · rintro ⟨⟨j,s⟩,t⟩
    exact (B.bandLocation j _ (footParam s t).property).1
  · intro p
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp a
      obtain ⟨j,hj⟩ := mem_iUnion.mp b
      obtain ⟨s,⟨t,ht,e⟩,_⟩ := joint_at_foot B hj hi
      exact ⟨⟨(j,s),⟨t,ht⟩⟩,e⟩
    · rintro ⟨⟨⟨j,s⟩,t⟩,e⟩
      change p.val ∈ (⋃ i, diskSet B i) ∧ p.val ∈ (⋃ k, bandSet B k)
      rw [← e]
      exact ⟨mem_iUnion_of_mem _ (foot_subset_disk B j s (inFoot j s t)),
        mem_iUnion_of_mem j ⟨_,(footParam s t).property,rfl⟩⟩

/-- The winding rank is the number of independent cycles in the presentation's
graph of disks and bands. Both attaching intervals count, even for a loop edge. -/
theorem winding_count_handles : Module.finrank ℤ (Winding (domain d)) + (B.disks+B.bands) =
    B.bands*2 + 1 := by
  let _ : ContractibleSpace ↥disk2 := disk_contractible
  let _ : ContractibleSpace ↥strip := strip_contractible
  let _ : ConnectedSpace (domain d) := isConnected_iff_connectedSpace.mp (domain_connected d)
  have A := componentCount_charts (diskCharts B)
  have E := componentCount_charts (bandCharts B)
  have F := componentCount_charts (footCharts B)
  simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] using
    (diskBandPair B).count A E F (componentCount_connected _) (hasLifts_charts (diskCharts B)
      (fun _ => hasLifts_contractible _)) (hasLifts_charts (bandCharts B) (fun _ => hasLifts_contractible _))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts
