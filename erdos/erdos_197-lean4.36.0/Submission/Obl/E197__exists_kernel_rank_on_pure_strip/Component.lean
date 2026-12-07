import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.Chart
import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.LineRigidity

namespace Submission.Obl.E197__exists_kernel_rank_on_pure_strip

open MeasureTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.StationaryArcKernels
open Submission.Lib.PhaseFibreGeometry

noncomputable section

/-- The ordinary projection cannot change along the identity component, even
when the component is taken inside the smaller angular kernel. -/
theorem sites_add_component {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {γ : Coeff} (A : Set Phase) (k v : angleKernel m γ) (hv : v ∈ connectedComponent 0) :
    k+v ∈ sites m γ A ↔ k ∈ sites m γ A := by
  let i : angleKernel m γ →+ m.group := AddSubgroup.inclusion inf_le_left
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hv' := hi.mapsTo_connectedComponent 0 hv
  rw [map_zero] at hv'
  have hπ : ordinaryProjection m (v : Phase) = 0 := (mem_ordinaryKernel_of_mem_component hm hv').2
  change ordinaryProjection m ((k : Phase) + (v : Phase)) ∈ A ↔ ordinaryProjection m k ∈ A
  rw [map_add, hπ, add_zero]

/-- Connected translations preserve the rank on eligible sites. Along the
dense real flow the entire line is eligible whenever one point is. Closedness
of the a.e. stabilizer of each rational sublevel passes to the component. -/
theorem kernel_component_invariance {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {γ : Coeff} (C : KernelChart m γ) (A : Set Phase) {R : angleKernel m γ → ℝ}
    (H : RankTests C.haar (sites m γ A) R)
    (v : angleKernel m γ) (hv : v ∈ connectedComponent 0) :
    ∀ᵐ k ∂C.haar, k ∈ sites m γ A → R (k+v) = R k := by
  let K := angleKernel m γ
  let S := sites m γ A
  let : CompactSpace K := isCompact_iff_compactSpace.mp (closed_angleKernel hm γ).isCompact
  let : SecondCountableTopology Torus := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → Torus))
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  let : C.haar.IsAddHaarMeasure := C.isHaar
  obtain ⟨u, hu, hd⟩ := Submission.Lib.PhaseFlows.exists_dense_component_flow K (closed_angleKernel hm γ)
  have huK (t : ℝ) : u t ∈ K := connectedComponentIn_subset _ _ (hd ▸ subset_closure (mem_range_self t))
  let g := u.codRestrict K huK
  have hg : Continuous g := hu.subtype_mk _
  have hgc (t : ℝ) : g t ∈ connectedComponent 0 := by
    have h := hg.mapsTo_connectedComponent 0
    rw [map_zero] at h
    exact h (isPreconnected_univ.subset_connectedComponent (mem_univ (0 : ℝ)) (mem_univ t))
  have hshift (k : K) (t : ℝ) : k+g t ∈ S ↔ k ∈ S := sites_add_component hm A k _ (hgc t)
  have hflow (t : ℝ) : ∀ᵐ k ∂C.haar, k ∈ S → R (k+g t) = R k := by
    have h := H.flow_eq g hg (fun k ↦ by
      by_cases h : k ∈ S
      · have he : {t | k+g t ∈ S} = univ := eq_univ_of_forall fun t ↦ (hshift k t).mpr h
        rw [he]
        exact ⟨isOpen_univ, isPreconnected_univ⟩
      · have he : {t | k+g t ∈ S} = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦ h ((hshift k t).mp ht)
        rw [he]
        exact ⟨isOpen_empty, isPreconnected_empty⟩) t
    exact h.mono fun k hk he ↦ hk he ((hshift k t).mpr he)
  have hvcl : v ∈ closure (range g) := by
    apply closure_subtype.mpr
    rw [← range_comp, show Subtype.val ∘ g = u from rfl, hd, connectedComponentIn_eq_image K.zero_mem]
    exact ⟨v, hv, rfl⟩
  let bin (q : ℚ) := S ∩ R ⁻¹' Iio (q : ℝ)
  have hbin (q : ℚ) : MeasurableSet (bin q) := H.measurable_sites.inter (H.measurable_rank measurableSet_Iio)
  let τ : ContinuousMap (K × K) K := ⟨fun p ↦ p.2+p.1, continuous_snd.add continuous_fst⟩
  have hcuts (q : ℚ) : (fun k ↦ k+v) ⁻¹' bin q =ᵐ[C.haar] bin q := by
    have hclosed := isClosed_setOfPred_preimage_ae_eq τ.curry.continuous
      (μ := C.haar) (ν := C.haar) (fun z ↦ measurePreserving_add_right C.haar z) (bin q)
      (hbin q).nullMeasurableSet (measure_ne_top _ _)
    apply closure_minimal (t := {z : K | τ.curry z ⁻¹' bin q =ᵐ[C.haar] bin q}) _ hclosed hvcl
    rintro _ ⟨t,rfl⟩
    change (fun k ↦ k+g t) ⁻¹' bin q =ᵐ[C.haar] bin q
    apply Filter.Eventually.set_eq
    filter_upwards [hflow t] with k hk
    change (k+g t ∈ S ∧ R (k+g t) < q) ↔ k ∈ S ∧ R k < q
    rw [hshift]
    exact and_congr_right fun hs ↦ by rw [hk hs]
  filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ (hcuts q).mem_iff] with k hk hs
  apply eq_of_forall_lt_rat_iff_lt
  intro q
  have h := hk q
  change (k+v ∈ S ∧ R (k+v) < q) ↔ k ∈ S ∧ R k < q at h
  exact ⟨fun hr ↦ (h.mp ⟨(sites_add_component hm A k v hv).mpr hs, hr⟩).2,
    fun hr ↦ (h.mpr ⟨hs, hr⟩).2⟩

end
end Submission.Obl.E197__exists_kernel_rank_on_pure_strip
