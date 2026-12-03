-- Adapted from: here:o011
import Submission.Lib.ResidueMeans

/-!
Measurable components of random open sections and the almost-everywhere
extension of a stationary identity from one logarithmic band.
-/
namespace Submission.Lib.DyadicSections

open MeasureTheory Filter ProbabilityTheory Set Submission.Lib.RankedDilation Submission.Lib.ResidueMeans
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

theorem isOpen_region {X : System} (F : BandFamily X) (P : X.states) (s : Phase) :
    IsOpen (F.region P s) := by
  rw [region_eq_union F (P,s)]
  exact isOpen_biUnion fun _ _ ↦ isOpen_Ioo

private theorem mem_component_iff_rat {O : Set ℝ} (ho : IsOpen O) {x y : ℝ} :
    y ∈ connectedComponentIn O x ↔ ∃ a b : ℚ,
      x ∈ Ioo (a : ℝ) b ∧ y ∈ Ioo (a : ℝ) b ∧ Icc (a : ℝ) b ⊆ O := by
  constructor
  · intro hy
    let C := connectedComponentIn O x
    have hx : x ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,hy⟩)
    have hmin : min x y ∈ C := (min_choice x y).elim (fun he ↦ by rw [he]; exact hx) (fun he ↦ by rw [he]; exact hy)
    have hmax : max x y ∈ C := (max_choice x y).elim (fun he ↦ by rw [he]; exact hx) (fun he ↦ by rw [he]; exact hy)
    have hc : IsOpen C := ho.connectedComponentIn
    obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.mem_nhds hmin)
    obtain ⟨l',u',⟨hl',hu'⟩,hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.mem_nhds hmax)
    obtain ⟨a,hla,ha⟩ := exists_rat_btwn hl
    obtain ⟨b,hb,hbu⟩ := exists_rat_btwn hu'
    refine ⟨a,b,⟨(lt_min_iff.mp ha).1, (max_lt_iff.mp hb).1⟩,
      ⟨(lt_min_iff.mp ha).2, (max_lt_iff.mp hb).2⟩, ?_⟩
    exact (isPreconnected_connectedComponentIn.Icc_subset
      (hsub ⟨hla,ha.trans hu⟩) (hsub' ⟨hl'.trans hb,hbu⟩)).trans (connectedComponentIn_subset O x)
  · rintro ⟨a,b,hx,hy,hsub⟩
    exact isPreconnected_Icc.subset_connectedComponentIn (Ioo_subset_Icc_self hx) hsub (Ioo_subset_Icc_self hy)

/-- The two sampling positions belong to the same connected component on a
jointly measurable set of states, residues and positions. -/
theorem measurableSet_component_graph {X : System} (F : BandFamily X) :
    MeasurableSet {v : ((X.states × Phase) × ℝ) × ℝ |
      v.2 ∈ connectedComponentIn (F.region v.1.1.1 v.1.1.2) v.1.2} := by
  simp_rw [mem_component_iff_rat (isOpen_region F _ _)]
  simp only [ofPred_exists, ofPred_and]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  exact (measurable_fst.snd measurableSet_Ioo).inter ((measurable_snd measurableSet_Ioo).inter
    ((measurableSet_subset_region F (isCompact_Icc (α := ℝ) (a := (a:ℝ)) (b := (b:ℝ))).isSigmaCompact).preimage measurable_fst.fst))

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
  have hopen : IsOpen O := isOpen_region F _ _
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

/-- The logarithmic parameter on a dyadic band has total mass one. -/
theorem logBand_probability : IsProbabilityMeasure logBand := by
  constructor
  rw [logBand, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Restricting to the positive axis, every exponential-null set is Lebesgue-null. -/
theorem positiveVolume_ac_exp : volume.restrict (Ioi (0 : ℝ)) ≪ expMeasure 1 := by
  apply LE.le.absolutelyContinuous_of_ae
  intro f hf
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), x ∈ f at hf
  rw [ae_withDensity_iff (f := exponentialPDF 1) ((measurable_exponentialPDFReal 1).ennreal_ofReal)] at hf
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact hf.mono fun x h hx ↦ h (ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos zero_lt_one hx)).ne'

/-- Lebesgue measure in the logarithmic parameter is absolutely continuous with
respect to the exponential law after exponentiating. -/
theorem logAxis_ac_exp : volume.map (fun t : ℝ ↦ (2:ℝ)^t) ≪ expMeasure 1 := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hnull
  rw [Measure.map_apply (by fun_prop) hS]
  have hnull' := positiveVolume_ac_exp hnull
  rw [Measure.restrict_apply' measurableSet_Ioi] at hnull'
  have hdiff : DifferentiableOn ℝ (Real.logb 2) (S ∩ Ioi (0:ℝ)) := by
    intro x hx
    exact ((Real.differentiableAt_log hx.2.ne').div_const _).differentiableWithinAt
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hnull')
  exact fun x hx ↦ ⟨(2:ℝ)^x, ⟨hx, Real.rpow_pos_of_pos (by norm_num) x⟩, Real.logb_rpow (by norm_num) (by norm_num)⟩

theorem exp_ac_logAxis : expMeasure 1 ≪ volume.map (fun t : ℝ ↦ (2:ℝ)^t) := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hnull
  let f := fun t : ℝ ↦ (2:ℝ)^t
  have hf : Measurable f := by dsimp [f]; fun_prop
  rw [Measure.map_apply hf hS] at hnull
  have hdiff : Differentiable ℝ f := fun t ↦
    ((hasDerivAt_id t).const_rpow (by norm_num : (0:ℝ)<2)).differentiableAt
  have hn : volume (S ∩ Ioi (0:ℝ)) = 0 := by
    apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff.differentiableOn hnull)
    intro x hx
    have he := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hx.2
    exact ⟨Real.logb 2 x, by change (2:ℝ) ^ _ ∈ S; rw [he]; exact hx.1,he⟩
  apply measure_eq_zero_iff_ae_notMem.mpr
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), x ∉ S
  rw [ae_withDensity_iff (f := exponentialPDF 1) ((measurable_exponentialPDFReal 1).ennreal_ofReal)]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn, (volume : Measure ℝ).ae_ne 0] with x hx hx0 hd hs
  exact hx ⟨hs, lt_of_le_of_ne (le_of_not_gt fun h ↦ hd (exponentialPDF_of_neg h)) hx0.symm⟩

/-- Exponential-a.e. identities apply to the normalized logarithmic mean. -/
theorem logBand_ac_exp : logBand ≪ expMeasure 1 :=
  ((Measure.restrict_le_self (s := Ioo (0:ℝ) 1) (μ := volume)).absolutelyContinuous.map
    (show Measurable (fun t : ℝ ↦ (2:ℝ)^t) by fun_prop)).trans logAxis_ac_exp

/-- For a translation-covariant predicate, all unit logarithmic bands have
the same measure of exceptions. -/
private theorem ae_from_unit_interval {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [SFinite μ] {T : Z → Z} (hT : MeasurePreserving T μ μ)
    {p : Z → ℝ → Prop} (hp : MeasurableSet {v : Z × ℝ | p v.1 v.2})
    (hcov : ∀ᵐ z ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), p (T z) t ↔ p z (t+1))
    (hin : ∀ᵐ z ∂μ, ∀ᵐ t ∂volume.restrict (Ioo 0 1), p z t) :
    ∀ᵐ z ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), p z t := by
  let ν := μ.prod (volume : Measure ℝ)
  let U : Z × ℝ → Z × ℝ := Prod.map T (fun t ↦ t-1)
  have hsub := measurePreserving_sub_right (volume : Measure ℝ) 1
  have hU : MeasurePreserving U ν ν := hT.prod hsub
  have hc : ∀ᵐ v ∂ν, p (T v.1) v.2 ↔ p v.1 (v.2+1) :=
    (Measure.ae_prod_iff_ae_ae ((hp.preimage (hT.measurable.prodMap measurable_id)).iff
      (hp.preimage (measurable_id.prodMap (measurable_id.add_const 1))))).mpr hcov
  have hc' := ((MeasurePreserving.id μ).prod hsub).quasiMeasurePreserving.ae hc
  let D (k : ℤ) := {v : Z × ℝ | v.2 ∈ Ioo (k:ℝ) (k+1) ∧ ¬p v.1 v.2}
  have hD (k : ℤ) : MeasurableSet (D k) := (measurable_snd measurableSet_Ioo).inter hp.compl
  have hadj (k : ℤ) : ν (D k) = ν (D (k+1)) := by
    refine (hU.measure_preimage (hD k).nullMeasurableSet).symm.trans (measure_congr ?_)
    filter_upwards [hc'] with v hv
    change (p (T v.1) (v.2-1) ↔ p v.1 (v.2-1+1)) at hv
    rw [sub_add_cancel] at hv
    change (v.2-1 ∈ Ioo (k:ℝ) (k+1) ∧ ¬p (T v.1) (v.2-1)) ↔
      v.2 ∈ Ioo ((k+1 : ℤ):ℝ) ((k+1 : ℤ)+1 : ℝ) ∧ ¬p v.1 v.2
    simp only [Int.cast_add,Int.cast_one,mem_Ioo,hv]
    exact and_congr_left fun _ ↦ ⟨fun ⟨h,h'⟩ ↦ ⟨by linarith,by linarith⟩,
      fun ⟨h,h'⟩ ↦ ⟨by linarith,by linarith⟩⟩
  have hzero : ν (D 0) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    apply (Measure.ae_prod_iff_ae_ae (hD 0).compl).mpr
    filter_upwards [hin] with z hz
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hz] with t ht ⟨hmem,hnot⟩
    exact hnot (ht (by simpa using hmem))
  have hall (k : ℤ) : ν (D k) = 0 := by
    exact Int.inductionOn' (motive := fun j ↦ ν (D j) = 0) k 0 hzero
      (fun j _ h ↦ (hadj j).symm.trans h)
      (fun j _ h ↦ (hadj (j-1)).trans (by simpa using h))
  have hnot := ae_all_iff.mpr fun k ↦ measure_eq_zero_iff_ae_notMem.mp (hall k)
  have hni : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range (Int.cast : ℤ → ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp ((countable_range _).measure_zero _)
  apply Measure.ae_ae_of_ae_prod (p := fun v : Z × ℝ ↦ p v.1 v.2)
  filter_upwards [hnot, Measure.quasiMeasurePreserving_snd.ae hni] with v hv hi
  by_contra h
  exact hv ⌊v.2⌋ ⟨⟨(Int.floor_le v.2).lt_of_ne (fun he ↦ hi ⟨_,he⟩), Int.lt_floor_add_one _⟩,h⟩

/-- A measurable doubling-covariant property that holds on the fundamental
logarithmic band holds on almost every positive layer of almost every state. -/
theorem ae_from_logBand {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {T : Z → Z} (hT : MeasurePreserving T μ μ) {p : Z → ℝ → Prop}
    (hp : MeasurableSet {v : Z × ℝ | p v.1 v.2})
    (hcov : ∀ᵐ z ∂μ, ∀ᵐ x ∂expMeasure 1, p (T z) x ↔ p z (2*x))
    (hin : ∀ᵐ z ∂μ, ∀ᵐ x ∂logBand, p z x) :
    ∀ᵐ z ∂μ, ∀ᵐ x ∂expMeasure 1, p z x := by
  have hf : Measurable (fun t : ℝ ↦ (2:ℝ)^t) := by fun_prop
  have h := ae_from_unit_interval hT (p := fun z t ↦ p z ((2:ℝ)^t))
    (hp.preimage (measurable_id.prodMap hf)) ?_ ?_
  · filter_upwards [h] with z hz
    exact exp_ac_logAxis.ae_le ((ae_map_iff hf.aemeasurable (hp.preimage measurable_prodMk_left)).mpr hz)
  · filter_upwards [hcov] with z hz
    have he := ae_of_ae_map hf.aemeasurable (logAxis_ac_exp.ae_le hz)
    simpa only [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,mul_comm _ (2:ℝ)] using he
  · exact hin.mono fun z hz ↦ ae_of_ae_map hf.aemeasurable hz

end
end Submission.Lib.DyadicSections
