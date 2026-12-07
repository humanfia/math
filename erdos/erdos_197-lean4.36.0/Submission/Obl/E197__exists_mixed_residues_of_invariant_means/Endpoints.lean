import Submission.Lib.ResidueMeans

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open MeasureTheory Filter Set Submission.Lib.RankedDilation Submission.Lib.ResidueMeans
open scoped ENNReal Topology
noncomputable section

private def activeIntervals {X : System} (F : BandFamily X) (z : X.states × Phase) : Set (ℚ × ℚ) :=
  {i | 0 < i.1 ∧ z ∈ F.active i.1 i.2}

private def realInterval (i : ℚ × ℚ) : Set ℝ := Ioo (i.1 : ℝ) i.2

private theorem region_eq_union {X : System} (F : BandFamily X) (z : X.states × Phase) :
    F.region z.1 z.2 = ⋃ i ∈ activeIntervals F z, realInterval i := by
  ext x
  simp only [BandFamily.region, mem_ofPred_eq, mem_iUnion, exists_prop, realInterval]
  constructor
  · rintro ⟨a,b,ha,hx,hab⟩
    exact ⟨(a,b), ⟨ha,hab⟩, hx⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hab⟩,hx⟩
    exact ⟨a,b,ha,hx,hab⟩

/-- Inclusion of a fixed σ-compact real set in the random open section is a
measurable event. For a compact set, finitely many active bands certify inclusion. -/
theorem measurableSet_subset_region {X : System} (F : BandFamily X) {S : Set ℝ}
    (hS : IsSigmaCompact S) : MeasurableSet {z : X.states × Phase | S ⊆ F.region z.1 z.2} := by
  classical
  have compactCase (K : Set ℝ) (hc : IsCompact K) :
      MeasurableSet {z : X.states × Phase | K ⊆ F.region z.1 z.2} := by
    have heq : {z : X.states × Phase | K ⊆ F.region z.1 z.2} =
        {z | ∃ L : Finset (ℚ × ℚ), (K ⊆ ⋃ i ∈ L, realInterval i) ∧
          ∀ i ∈ L, i ∈ activeIntervals F z} := by
      ext z
      simp only [mem_ofPred_eq, region_eq_union]
      constructor
      · intro hz
        obtain ⟨L,hL,hfin,hcover⟩ := hc.elim_finite_subcover_image
          (fun _ _ ↦ isOpen_Ioo) hz
        exact ⟨hfin.toFinset, by simpa [realInterval] using hcover,
          fun i hi ↦ hL (hfin.mem_toFinset.mp hi)⟩
      · rintro ⟨L,hcover,hL⟩
        exact hcover.trans (biUnion_subset_biUnion_left hL)
    rw [heq]
    simp only [ofPred_exists, ofPred_and, ofPred_forall, activeIntervals]
    exact MeasurableSet.iUnion fun L ↦ (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        (MeasurableSet.const _).inter (F.measurable_active i.1 i.2))
  obtain ⟨K,hc,rfl⟩ := hS
  simp only [iUnion_subset_iff, ofPred_forall]
  exact MeasurableSet.iInter fun n ↦ compactCase (K n) (hc n)

/-- Missing points below and above each member bound its whole connected
component away from zero and infinity. -/
private theorem boundedComponents_of_gaps {O : Set ℝ} (ho : IsOpen O)
    (hgaps : ∀ x ∈ O, (∃ u, 0 < u ∧ u < x ∧ u ∉ O) ∧ (∃ v, x < v ∧ v ∉ O)) :
    BoundedComponents O := by
  intro x hx
  obtain ⟨⟨u,hu,hux,hug⟩,⟨v,hxv,hvg⟩⟩ := hgaps x hx
  let C := connectedComponentIn O x
  have hc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hsub : C ⊆ O := connectedComponentIn_subset O x
  have hlo : u ∈ lowerBounds C := by
    intro y hy
    by_contra! h
    exact hug (hsub (hc.Icc_subset hy hxC ⟨h.le,hux.le⟩))
  have hhi : v ∈ upperBounds C := by
    intro y hy
    by_contra! h
    exact hvg (hsub (hc.Icc_subset hxC hy ⟨hxv.le,h.le⟩))
  have hopen : IsOpen C := ho.connectedComponentIn
  have hinner : C ⊆ Ioo (sInf C) (sSup C) := by
    intro y hy
    obtain ⟨a,b,⟨hay,hyb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hy)
    obtain ⟨a',haa',ha'y⟩ := exists_between hay
    obtain ⟨b',hyb',hb'b⟩ := exists_between hyb
    exact ⟨(csInf_le ⟨u,hlo⟩ (hab ⟨haa',ha'y.trans hyb⟩)).trans_lt ha'y,
      hyb'.trans_le (le_csSup ⟨v,hhi⟩ (hab ⟨hay.trans hyb',hb'b⟩))⟩
  exact ⟨sInf C,sSup C,hu.trans_le (le_csInf hc.nonempty hlo),
    (hinner hxC).1.trans (hinner hxC).2,
    hinner.antisymm (hc.Ioo_csInf_csSup_subset ⟨u,hlo⟩ ⟨v,hhi⟩)⟩

/-- Nested events of equal successive measures agree along the whole integer
chain almost surely. -/
private theorem ae_all_nested_events {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {T : Z → Z} (hT : MeasurePreserving T μ μ)
    (B : ℤ → Set Z) (hB : ∀ k, MeasurableSet (B k))
    (hmono : ∀ k, B k ⊆ B (k+1) ∨ B (k+1) ⊆ B k)
    (hstep : ∀ k, T ⁻¹' B k =ᵐ[μ] B (k+1)) :
    ∀ᵐ z ∂μ, ∀ k l : ℤ, z ∈ B k → z ∈ B l := by
  have adj (k : ℤ) : B k =ᵐ[μ] B (k+1) := by
    have heq : μ (B k) = μ (B (k+1)) :=
      (hT.measure_preimage (hB k).nullMeasurableSet).symm.trans (measure_congr (hstep k))
    rcases hmono k with h | h
    · exact ae_eq_of_subset_of_measure_ge h heq.ge (hB k).nullMeasurableSet (measure_ne_top _ _)
    · exact (ae_eq_of_subset_of_measure_ge h heq.le (hB _).nullMeasurableSet (measure_ne_top _ _)).symm
  filter_upwards [ae_all_iff.mpr adj] with z hz k l hk
  refine Int.inductionOn' (motive := fun n ↦ z ∈ B n) l k hk
    (fun j _ h ↦ (hz j).mp h) (fun j _ h ↦ ?_)
  exact (hz (j-1)).mpr (by simpa using h)

/-- An almost surely dilation-covariant family of open positive sections has
only bounded components on every proper section, up to a product-null set. -/
theorem ae_bounded_components {X : System} (H : Measure Phase) [IsFiniteMeasure H]
    (F : BandFamily X) (hT : MeasurePreserving X.step (X.invariant : Measure X.states) X.invariant)
    (hF : F.Covariant H) :
    ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂H,
      F.region P s ≠ Ioi 0 → BoundedComponents (F.region P s) := by
  let μ := (X.invariant : Measure X.states).prod H
  let T : X.states × Phase → X.states × Phase := Prod.map X.step id
  have hmp : MeasurePreserving T μ μ := hT.prod (MeasurePreserving.id H)
  let r (k : ℤ) := (2:ℝ)^k
  have hr (k : ℤ) : r (k+1) = 2*r k := by simp [r,zpow_add₀, mul_comm]
  have hpos (k : ℤ) : 0 < r k := by dsimp [r]; positivity
  have hlt (k : ℤ) : r k < r (k+1) := by rw [hr]; linarith [hpos k]
  let B (lo : Bool) (k : ℤ) : Set (X.states × Phase) :=
    {z | (if lo then Ioo 0 (r k) else Ioi (r k)) ⊆ F.region z.1 z.2}
  have hB (lo : Bool) (k : ℤ) : MeasurableSet (B lo k) := by
    cases lo
    · apply measurableSet_subset_region F (S := Ioi (r k))
      let : LocallyCompactSpace (Ioi (r k)) := isOpen_Ioi.isOpenEmbedding_subtypeVal.locallyCompactSpace
      exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    · apply measurableSet_subset_region F (S := Ioo 0 (r k))
      let : LocallyCompactSpace (Ioo 0 (r k)) := isOpen_Ioo.isOpenEmbedding_subtypeVal.locallyCompactSpace
      exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hall (lo : Bool) : ∀ᵐ z ∂μ, ∀ k l : ℤ, z ∈ B lo k → z ∈ B lo l := by
    apply ae_all_nested_events hmp _ (hB lo)
    · intro k
      cases lo
      · exact Or.inl fun z hz ↦ (Ioi_subset_Ioi (hlt k).le).trans hz
      · exact Or.inr fun z hz ↦ (Ioo_subset_Ioo_right (hlt k).le).trans hz
    · intro k
      apply (Measure.ae_prod_iff_ae_ae (p := fun z : X.states × Phase ↦
        z ∈ T ⁻¹' B lo k ↔ z ∈ B lo (k+1)) (((hB lo k).preimage hmp.measurable).iff (hB lo (k+1)))).mpr
      filter_upwards [hF] with P hP
      filter_upwards [hP] with s hs
      change ((if lo then Ioo 0 (r k) else Ioi (r k)) ⊆ F.region (X.step P) s) ↔ _
      rw [hs]
      change _ ↔ (if lo then Ioo 0 (r (k+1)) else Ioi (r (k+1))) ⊆ F.region P s
      rw [hr]
      cases lo
      · constructor
        · intro h y hy
          have hy' : r k < y/2 := by change 2 * r k < y at hy; linarith
          have := h (show y/2 ∈ Ioi (r k) from hy')
          simpa only [mem_preimage, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using this
        · intro h x hx
          exact h (show 2*r k < 2*x from mul_lt_mul_of_pos_left hx (by norm_num))
      · constructor
        · intro h y hy
          obtain ⟨hy,hy'⟩ := hy
          have := h (show y/2 ∈ Ioo 0 (r k) from ⟨by positivity, by linarith⟩)
          simpa only [mem_preimage, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using this
        · intro h x hx
          exact h ⟨mul_pos (by norm_num) hx.1,mul_lt_mul_of_pos_left hx.2 (by norm_num)⟩
  apply Measure.ae_ae_of_ae_prod (p := fun z : X.states × Phase ↦ F.region z.1 z.2 ≠ Ioi 0 → BoundedComponents (F.region z.1 z.2))
  filter_upwards [hall true, hall false] with z hl hu hproper
  let O := F.region z.1 z.2
  have hopen : IsOpen O := by
    change IsOpen (F.region z.1 z.2)
    rw [region_eq_union]
    exact isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  have hposO : O ⊆ Ioi 0 := by
    rintro x ⟨a,b,ha,hx,_⟩
    exact (show (0:ℝ) < (a:ℝ) by exact_mod_cast ha).trans hx.1
  obtain ⟨y,hy,hny⟩ : ∃ y : ℝ, 0 < y ∧ y ∉ O := by
    by_contra! h
    exact hproper (hposO.antisymm (fun _ hx ↦ h _ hx))
  apply boundedComponents_of_gaps hopen
  intro x hx
  obtain ⟨k,hk,hk'⟩ := exists_mem_Ico_zpow (hposO hx) (by norm_num : (1:ℝ)<2)
  obtain ⟨l,hl',hl''⟩ := exists_mem_Ioc_zpow hy (by norm_num : (1:ℝ)<2)
  constructor
  · by_contra! h
    have hsub : z ∈ B true k := fun u hmem ↦ h u hmem.1 (hmem.2.trans_le hk)
    have H := hl k (l+1+1) hsub
    exact hny (H ⟨hy,hl''.trans_lt (hlt (l+1))⟩)
  · by_contra! h
    have hsub : z ∈ B false (k+1) := fun u hmem ↦ h u (hk'.trans hmem)
    exact hny (hu (k+1) l hsub hl')

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
