import Mathlib

/-! Reflection on a compact connected fibre with its Haar probability. -/

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open MeasureTheory Filter Set
open scoped ENNReal Pointwise Topology

noncomputable section

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [PreconnectedSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

/-- A nonnull family of translates of a set with the same pullback under doubling
makes the set null or conull. -/
private theorem null_or_conull_of_tied_translates
    (hdbl : MeasurePreserving (fun x : K ↦ x+x) μ μ)
    {A B D : Set K} (hB : MeasurableSet B) (hD : MeasurableSet D) (hpos : 0 < μ D)
    (he : ∀ᵐ t ∂μ, t ∈ D → A =ᵐ[μ] ((fun x : K ↦ x+x-t) ⁻¹' B)ᶜ) :
    μ B = 0 ∨ μ B = 1 := by
  obtain ⟨N,hsub,hN,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let E := D \ N
  have hE : MeasurableSet E := hD.diff hN
  have hEpos : 0 < μ E := by
    rwa [show μ E = μ D from measure_sdiff_null hzero]
  have good (t : K) (ht : t ∈ E) : A =ᵐ[μ] ((fun x : K ↦ x+x-t) ⁻¹' B)ᶜ :=
    Classical.byContradiction fun hn ↦ ht.2 (hsub (fun h ↦ hn (h ht.1)))
  let H := AddAction.aestabilizer K μ B
  have hdiff : E - E ⊆ (H : Set K) := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    have eq := (good u hu).symm.trans (good v hv)
    have htrans : u +ᵥ B =ᵐ[μ] v +ᵥ B := by
      rw [← hdbl.map_eq]
      apply (ae_map_iff hdbl.measurable.aemeasurable
        ((hB.const_vadd u).iff (hB.const_vadd v))).mpr
      filter_upwards [eq] with x hx
      change (x+x ∈ u +ᵥ B) ↔ (x+x ∈ v +ᵥ B)
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, sub_eq_neg_add, add_comm] using not_iff_not.mp hx
    have hh := (vadd_set_ae_eq (-v)).mpr htrans
    change (u-v) +ᵥ B =ᵐ[μ] B
    simpa [vadd_vadd, sub_eq_neg_add] using hh
  have ho := H.isOpen_of_mem_nhds (mem_of_superset
    (Measure.sub_mem_nhds_zero_of_addHaar_pos μ E hE hEpos) hdiff)
  have htop : H = ⊤ := by
    apply SetLike.coe_injective
    exact (show IsClopen (H : Set K) from ⟨H.isClosed_of_isOpen ho, ho⟩).eq_univ ⟨0,H.zero_mem⟩
  rcases eventuallyEmptyOrUniv_iff'.mp (AddAction.aeconst_of_aestabilizer_eq_top K
    hB.nullMeasurableSet htop) with h | h
  · exact Or.inl (by simpa using measure_congr (μ := μ) h)
  · exact Or.inr (by simpa using measure_congr (μ := μ) h)

/-- Two supported reference sets which cannot reflect to a nonnull anchor set have
combined measure at most one. The bound is strict if both sets have positive mass. -/
theorem connected_reflection_bound (hdbl : MeasurePreserving (fun x : K ↦ x+x) μ μ)
    {A B D : Set K} (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hpos : 0 < μ D)
    (hexcl : ∀ᵐ t ∂μ, t ∈ D → ∀ᵐ x ∂μ, x ∈ A → x+x-t ∉ B) :
    μ A + μ B ≤ 1 ∧ (0 < μ A → 0 < μ B → μ A + μ B < 1) := by
  let F (t : K) := (fun x : K ↦ x+x-t) ⁻¹' B
  have hm (t : K) : MeasurableSet (F t) := hB.preimage (by fun_prop)
  have hmF (t : K) : μ (F t) = μ B :=
    ((measurePreserving_sub_right μ t).comp hdbl).measure_preimage hB.nullMeasurableSet
  have he : ∀ t, μ (F t)ᶜ + μ B = 1 := fun t ↦ by
    rw [← hmF t, add_comm, prob_add_prob_compl (hm t)]
  have hnot : ¬ ∀ᵐ t ∂μ, t ∉ D := fun hn ↦ hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr hn)
  have hsome : ∃ t, t ∈ D ∧ A ≤ᵐ[μ] (F t)ᶜ := by
    by_contra! h
    exact hnot (hexcl.mono fun t ht htD ↦ h t htD (ht htD))
  obtain ⟨t,_,ht⟩ := hsome
  have hle := (add_le_add_left (measure_mono_ae ht) (μ B)).trans_eq (he t)
  refine ⟨hle, fun hap hbp ↦ hle.lt_of_ne ?_⟩
  intro heq
  have hcover : ∀ᵐ t ∂μ, t ∈ D → A =ᵐ[μ] (F t)ᶜ := by
    filter_upwards [hexcl] with t ht htD
    apply ae_eq_of_ae_subset_of_measure_ge (show A ≤ᵐ[μ] (F t)ᶜ from ht htD) _ hA.nullMeasurableSet (by finiteness)
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ B)).mp ((he t).trans heq.symm).le
  rcases null_or_conull_of_tied_translates hdbl hB hD hpos hcover with hz | hone
  · exact hbp.ne' hz
  · rw [hone] at heq
    exact (ENNReal.lt_add_right ENNReal.one_ne_top hap.ne').ne (heq.symm.trans (add_comm _ _))

end
end Submission.Obl.E197__ordinary_rank_sections_reflection
