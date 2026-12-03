import Submission.Lib.OrdinaryResidueCells
import Submission.Obl.E197__stationary_half_arcs_null_on_band.KernelHalves
import Submission.Obl.E197__stationary_half_arcs_null_on_band.OpposingCarries
import Submission.Obl.E197__stationary_half_arcs_null_on_band.PreparedWindows

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Set Function Filter MeasureTheory
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open Submission.Lib.OrdinaryResidueCells Submission.Lib.StationaryArcKernels
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

noncomputable section

def residueGroup (m : Model) := (shiftGroup m).map (ordinaryProjection m)

def fixedKernel (m : Model) (γ : Coeff) := (shiftGroup m).comap (angleKernel m γ).subtype

theorem closed_angleKernel {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) (γ : Coeff) :
    IsClosed (angleKernel m γ : Set Phase) :=
  hm.2.2.1.inter (isClosed_singleton.preimage (continuous_evalChar γ))

theorem closed_fixedKernel (m : Model) (γ : Coeff) :
    IsClosed (fixedKernel m γ : Set (angleKernel m γ)) :=
  (AddSubgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val

theorem closed_residueGroup (m : Model) : IsClosed (residueGroup m : Set Phase) :=
  ((AddSubgroup.isClosed_topologicalClosure _).isCompact.image (continuous_ordinaryProjection m)).isClosed

private theorem ordinary_in_residueGroup {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {p : Phase} (hp : p ∈ m.group) : ordinaryProjection m p ∈ residueGroup m := by
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  have hs : ∀ᵐ q ∂m.haar, ordinaryProjection m q ∈ residueGroup m := ordinary_in_shift_image hm
  have hpres : MeasurePreserving (fun q : Phase ↦ p+q) m.haar m.haar :=
    ⟨measurable_const_add _, hm.2.2.2.2.2.2.1 _ hp⟩
  obtain ⟨q,hq,hpq⟩ := (hs.and (hpres.quasiMeasurePreserving.ae hs)).exists
  simpa only [map_add, add_sub_cancel_right] using (residueGroup m).sub_mem hpq hq

def kernelProjection {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) (γ : Coeff) :
    angleKernel m γ →+ residueGroup m :=
  ((ordinaryProjection m).comp (angleKernel m γ).subtype).codRestrict _ fun k ↦
    ordinary_in_residueGroup hm k.property.1

theorem continuous_kernelProjection {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) (γ : Coeff) :
    Continuous (kernelProjection hm γ) :=
  ((continuous_ordinaryProjection m).comp continuous_subtype_val).subtype_mk _

theorem surjective_fixed_projection {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (hp : Prepared m γ) :
    Surjective ((kernelProjection hm γ).comp (fixedKernel m γ).subtype) := by
  rintro ⟨s,h,hh,rfl⟩
  suffices ∃ k ∈ shiftGroup m, ordinaryProjection m k = ordinaryProjection m h ∧ evalChar γ k = 0 by
    obtain ⟨k,hk,hπ,hχ⟩ := this
    exact ⟨⟨⟨k,shiftGroup_le hm hk,hχ⟩,hk⟩, Subtype.ext hπ⟩
  rcases hp with hinf | ⟨hz,-⟩
  · obtain ⟨v,hv,hvπ,hvχ⟩ := shift_surjective_on_zero_residue hm γ hinf (evalChar γ h)
    exact ⟨h-v, (shiftGroup m).sub_mem hh hv, by rw [map_sub,hvπ,sub_zero],
      by rw [map_sub,hvχ,sub_self]⟩
  · have hle : shiftGroup m ≤ (evalChar γ).ker :=
      AddSubgroup.topologicalClosure_minimal _ (AddSubgroup.zmultiples_le.mpr hz)
        (isClosed_singleton.preimage (continuous_evalChar γ))
    exact ⟨h, hh, rfl, hle hh⟩

/-- The Haar measure on the residue image pulls back the model's ordinary Haar. -/
theorem residue_probability {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) :
    let σ := m.ordinaryHaar.comap ((↑) : residueGroup m → Phase)
    IsProbabilityMeasure σ ∧ σ.IsAddHaarMeasure ∧
      σ.map ((↑) : residueGroup m → Phase) = m.ordinaryHaar := by
  let π := ordinaryProjection m
  have hmπ : Measurable π := (continuous_ordinaryProjection m).measurable
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let : IsProbabilityMeasure m.ordinaryHaar := (Measure.isProbabilityMeasure_map_iff hmπ.aemeasurable).2 inferInstance
  have hs : ∀ᵐ s ∂m.ordinaryHaar, s ∈ residueGroup m :=
    (ae_map_iff hmπ.aemeasurable (closed_residueGroup m).measurableSet).mpr (ordinary_in_shift_image hm)
  have hpres : MeasurePreserving ((↑) : residueGroup m → Phase)
      (m.ordinaryHaar.comap ((↑) : residueGroup m → Phase)) m.ordinaryHaar :=
    measurePreserving_subtype_coe_comap_of_ae_mem (closed_residueGroup m).measurableSet hs
  refine ⟨⟨by simpa only [preimage_univ, measure_univ] using
    hpres.measure_preimage MeasurableSet.univ.nullMeasurableSet⟩,
    isAddHaarMeasure_comap_subgroupCoe _ (closed_residueGroup m) _ hs ?_, hpres.map_eq⟩
  rintro _ ⟨p,hp,rfl⟩
  change (m.haar.map π).map (fun q ↦ π p+q) = m.haar.map π
  have hh := congrArg (fun ν : Measure Phase ↦ ν.map π)
    (hm.2.2.2.2.2.2.1 p (shiftGroup_le hm hp))
  rw [Measure.map_map hmπ (measurable_const_add _)] at hh
  rwa [Measure.map_map (measurable_const_add _) hmπ]

theorem target_mem_sites {m : Model} {γ : Coeff} (C : KernelChart m γ)
    (A : Set Phase) (i : ℤ) (h k : angleKernel m γ) :
    C.target i h k ∈ sites m γ A ↔ k+k-h ∈ sites m γ A := by
  let π := (ordinaryProjection m).comp (angleKernel m γ).subtype
  have hz : π C.turn = 0 := (C.lift_mem 1).2
  change π (k+k-h+i • C.turn) ∈ A ↔ π (k+k-h) ∈ A
  rw [map_add, map_zsmul, hz, zsmul_zero, add_zero]

/-- Apply the joint Haar law and reflected-rank tie theorem to this strip. -/
theorem opposing_carries_on_strip {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {lo hi : ℝ} (W : PureStrip m lo hi) (hp : Prepared m W.character)
    (C : KernelChart m W.character) (R : KernelRank W C)
    (hweak : ∀ h : angleKernel m W.character, (h : Phase) ∈ shiftOrbit m → ∀ᵐ k ∂C.haar,
      k ∈ sites m W.character W.residues → k+k-h ∈ sites m W.character W.residues →
        R.rank (C.target 1 h k) ≤ R.rank k) :
    ∃ h : angleKernel m W.character, (h : Phase) ∈ shiftOrbit m ∧
      (∀ᵐ k ∂C.haar, k ∈ sites m W.character W.residues → k+k-h ∈ sites m W.character W.residues →
        R.rank (C.target 1 h k) < R.rank k) ∧
      ∃ᵐ k ∂C.haar, k ∈ sites m W.character W.residues ∧ k+k-h ∈ sites m W.character W.residues ∧
        R.rank k < R.rank (C.target 0 h k) := by
  let K := angleKernel m W.character
  let H := fixedKernel m W.character
  let S := residueGroup m
  let : CompactSpace K := isCompact_iff_compactSpace.mp (closed_angleKernel hm W.character).isCompact
  let : CompactSpace H := isCompact_iff_compactSpace.mp (closed_fixedKernel m W.character).isCompact
  let : CompactSpace S := isCompact_iff_compactSpace.mp (closed_residueGroup m).isCompact
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set Phase)
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set K)
  let : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set Phase)
  let : C.haar.IsAddHaarMeasure := C.isHaar
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  let η : Measure H := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure η := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let σ := m.ordinaryHaar.comap ((↑) : S → Phase)
  obtain ⟨hprob,hhaar,hmap⟩ := residue_probability hm
  let : IsProbabilityMeasure σ := hprob
  let : σ.IsAddHaarMeasure := hhaar
  let π := kernelProjection hm W.character
  have hturn : π C.turn = 0 := Subtype.ext (C.lift_mem 1).2
  have hdiv (z : K) (hz : π z = 0) : ∃ v : K, π v = 0 ∧ (z = v+v ∨ z = v+v+C.turn) := by
    obtain ⟨v,hv,hz'⟩ := exists_angleKernel_half_or_turn hm C.lift C.lift_mem C.angle_lift z
      (congrArg Subtype.val hz)
    exact ⟨v,Subtype.ext hv,hz'.imp Subtype.ext Subtype.ext⟩
  let A := ((↑) : S → Phase) ⁻¹' W.residues
  have hA : MeasurableSet A := measurable_subtype_coe W.measurable_residues
  have hpos : 0 < σ A := by
    change 0 < σ (((↑) : S → Phase) ⁻¹' W.residues)
    rw [← Measure.map_apply measurable_subtype_coe W.measurable_residues, hmap]
    exact W.positive_residues
  obtain ⟨h, -, hlt, hinc⟩ := exists_anchor_opposing_carries C.haar η σ π
    (continuous_kernelProjection hm W.character) H.subtype continuous_subtype_val
    (surjective_fixed_projection hm hp) C.turn hturn hdiv hA hpos R.measurable_rank R.atomless
    R.progressions C.double_nonsingular (fun h _ ↦ by
      filter_upwards [hweak h.val h.property] with k hk hks hts
      simpa only [KernelChart.target, one_zsmul, AddSubgroup.subtype_apply] using hk hks hts)
  refine ⟨h.val,h.property,?_,?_⟩
  · filter_upwards [hlt] with k hk hks hts
    simpa only [KernelChart.target, one_zsmul, AddSubgroup.subtype_apply] using hk hks hts
  · apply frequently_ae_iff.mpr
    simp only [KernelChart.target, zero_zsmul, add_zero]
    exact hinc.ne'

end
end Submission.Obl.E197__stationary_half_arcs_null_on_band
