import Submission.Lib.PhaseFactorKernel
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Haar

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open scoped Topology

/-- Every ordinary residue has a representative in the closed shift orbit. -/
theorem shift_representative {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e)
    {p : Phase} (hp : p ∈ d.group) :
    ∃ a ∈ shiftGroup d, ordinaryProjection d a = ordinaryProjection d p := by
  obtain ⟨-, -, -, -, -, -, -, hlim, hcoord, hrates, -⟩ := hd
  let H := shiftGroup d
  let R := H.map (ordinaryProjection d)
  have hclosed : IsClosed (R : Set Phase) :=
    ((AddSubgroup.isClosed_topologicalClosure _).isCompact.image (continuous_ordinaryProjection d)).isClosed
  have hs : d.shift ∈ H :=
    subset_closure (AddSubgroup.mem_zmultiples d.shift)
  have hconst (j : ℕ) : ordinaryProjection d (d.frequency j) = ordinaryProjection d d.shift := by
    funext n
    change d.frequency j (d.ordinaryCoordinate n) = d.shift (d.ordinaryCoordinate n)
    exact (hcoord j n).trans (tendsto_nhds_unique ((tendsto_pi_nhds.mp hlim) _)
      (tendsto_const_nhds.congr (fun j ↦ (hcoord j n).symm))).symm
  apply Submission.Lib.PhaseFlows.mem_of_annihilator R hclosed
  intro γ hγ
  have hrow (j : ℕ) : characterValue (γ.mapDomain d.ordinaryCoordinate) (d.frequency j) = 0 := by
    rw [show characterValue (γ.mapDomain d.ordinaryCoordinate) (d.frequency j) =
      characterValue γ (ordinaryProjection d (d.frequency j)) from
        Submission.Lib.PhaseFactorKernel.character_pullback _ _ _, hconst]
    exact hγ _ ⟨_, hs, rfl⟩
  by_contra hne
  have hp' : characterValue (γ.mapDomain d.ordinaryCoordinate) p ≠ 0 := by
    rw [Submission.Lib.PhaseFactorKernel.character_pullback]
    exact hne
  have htop := (hrates (γ.mapDomain d.ordinaryCoordinate)).2 ⟨p, hp, hp'⟩
  exact not_tendsto_const_atTop (0 : ℝ) atTop (by
    simpa only [hrow, norm_zero, mul_zero] using htop)

theorem image_double_kernel {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e) :
    (fun z : Phase ↦ z + z) '' (ordinaryKernel d : Set Phase) = ordinaryKernel d := by
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (ordinaryKernel d).add_mem hz hz
  · intro z hz
    obtain ⟨u, _, hu⟩ := exists_dense_flow hd
    let C := (fun z : Phase ↦ z + z) '' (ordinaryKernel d : Set Phase)
    have hclosed : IsClosed C := ((isClosed_ordinaryKernel hd).isCompact.image
      (continuous_id.add continuous_id)).isClosed
    have hsub : range u ⊆ ((↑) : ordinaryKernel d → Phase) ⁻¹' C := by
      rintro _ ⟨t,rfl⟩
      refine ⟨u (t / 2), (u (t / 2)).property, ?_⟩
      change ((u (t/2) + u (t/2) : ordinaryKernel d) : Phase) = _
      rw [← map_add, show t / 2 + t / 2 = t by ring]
    exact closure_minimal hsub (hclosed.preimage continuous_subtype_val) (hu ⟨z,hz⟩)

/-- Independent samples from the shift group and the ordinary kernel add to full Haar. -/
structure SplitHaar (d : Model) where
  shifts : Measure Phase
  kernel : Measure Phase
  shifts_on : HaarOn (shiftGroup d) shifts
  kernel_on : HaarOn (ordinaryKernel d) kernel
  add : MeasurePreserving (fun p : Phase × Phase ↦ p.1 + p.2) (shifts.prod kernel) d.haar
  double : MeasurePreserving (fun z ↦ z + z) kernel kernel

noncomputable def splitHaar {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e) : SplitHaar d := by
  classical
  let H := shiftGroup d
  let K := ordinaryKernel d
  have hex (G : AddSubgroup Phase) (hG : IsClosed (G : Set Phase)) :
      ∃ μ, HaarOn G μ := by
    -- Normalized Haar on the closed subgroup, pushed into the ambient phase space.
    let : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
    let μ : Measure G := Measure.addHaarMeasure ⊤
    have hcoe : Measurable ((↑) : G → Phase) := continuous_subtype_val.measurable
    refine ⟨μ.map Subtype.val, ⟨?_, ?_, ?_⟩⟩
    · constructor
      rw [Measure.map_apply hcoe MeasurableSet.univ, preimage_univ]
      exact Measure.addHaarMeasure_self (K₀ := ⊤)
    · exact (ae_map_iff hcoe.aemeasurable hG.measurableSet).mpr (.of_forall Subtype.property)
    · intro a ha
      let b : G := ⟨a,ha⟩
      rw [Measure.map_map (measurable_const_add a) hcoe]
      change μ.map (Subtype.val ∘ (b + ·)) = _
      rw [← Measure.map_map hcoe (measurable_const_add b), map_add_left_eq_self]
  let μ := (hex H (AddSubgroup.isClosed_topologicalClosure _)).choose
  let ν := (hex K (isClosed_ordinaryKernel hd)).choose
  have hμ : HaarOn H μ := (hex H (AddSubgroup.isClosed_topologicalClosure _)).choose_spec
  have hν : HaarOn K ν := (hex K (isClosed_ordinaryKernel hd)).choose_spec
  refine ⟨μ, ν, hμ, hν, ?_, ?_⟩
  · let add : Phase × Phase →+ Phase := AddMonoidHom.fst Phase Phase + AddMonoidHom.snd Phase Phase
    let : MeasurableAdd₂ (Phase × Phase) := ⟨(measurable_fst.fst.add measurable_snd.fst).prodMk
      (measurable_fst.snd.add measurable_snd.snd)⟩
    apply (hμ.prod hν).preserving (model_haar hd) add measurable_add hd.2.2.1.measurableSet
    apply subset_antisymm
    · rintro _ ⟨⟨a,z⟩, ⟨ha,hz⟩, rfl⟩
      exact d.group.add_mem (shiftGroup_le hd ha) hz.1
    · intro p hp
      obtain ⟨a, ha, he⟩ := shift_representative hd hp
      refine ⟨(a, p-a), ⟨ha, d.group.sub_mem hp (shiftGroup_le hd ha), ?_⟩, ?_⟩
      · change ordinaryProjection d (p-a) = 0
        rw [map_sub, he, sub_self]
      · change a + (p-a) = p
        abel
  · let dbl : Phase →+ Phase := AddMonoidHom.id Phase + AddMonoidHom.id Phase
    exact hν.preserving hν dbl (measurable_id.add measurable_id)
      (isClosed_ordinaryKernel hd).measurableSet (image_double_kernel hd)

end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
