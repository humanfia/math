import Submission.Obl.E197__dyadic_component_averaging_rigidity.ComponentTransport

/-!
Rational tests for the component hypotheses make them measurable in the state and residue.
This permits both orders of disintegration in the invariant band-mean inequality.
-/

open Filter MeasureTheory Set
open Submission.Lib.RankedDilation Submission.Lib.ResidueMeans Submission.Lib.DyadicSections
open scoped ENNReal Topology

namespace Submission.Obl.E197__dyadic_component_averaging_rigidity

noncomputable section

private theorem bounded_iff_rat {O : Set ℝ} (hO : IsOpen O) :
    BoundedComponents O ↔ ∀ q : ℚ, (q:ℝ) ∈ O → ∃ l u : ℚ, 0 < l ∧
      ∀ r : ℚ, (r:ℝ) ∈ connectedComponentIn O (q:ℝ) → (r:ℝ) ∈ Icc (l:ℝ) u := by
  constructor
  · intro hb q hq
    obtain ⟨a,b,ha,_,hc⟩ := hb q hq
    obtain ⟨l,hl,hla⟩ := exists_rat_btwn ha
    obtain ⟨u,hbu⟩ := exists_rat_gt b
    refine ⟨l,u, by exact_mod_cast hl, ?_⟩
    intro r hr
    rw [hc] at hr
    exact ⟨(hla.trans hr.1).le,(hr.2.trans hbu).le⟩
  · intro hq x hx
    let C := connectedComponentIn O x
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hop : IsOpen C := hO.connectedComponentIn
    obtain ⟨q,hqC⟩ := Rat.denseRange_cast.exists_mem_open hop ⟨x,hxC⟩
    obtain ⟨l,u,hl,hlru⟩ := hq q (connectedComponentIn_subset _ _ hqC)
    have hsub : C ⊆ Icc (l:ℝ) u := by
      intro y hy
      by_contra hn
      obtain ⟨r,hr,hr'⟩ := Rat.denseRange_cast.exists_mem_open (hop.inter isClosed_Icc.isOpen_compl)
        ⟨y, hy, hn⟩
      exact hr' (hlru r (connectedComponentIn_eq hqC ▸ hr))
    have hlo : (l:ℝ) ∈ lowerBounds C := fun y hy => (hsub hy).1
    have hhi : (u:ℝ) ∈ upperBounds C := fun y hy => (hsub hy).2
    have hinner := interior_maximal (subset_Icc_csInf_csSup (s := C) ⟨(l:ℝ),hlo⟩ ⟨(u:ℝ),hhi⟩) hop
    rw [interior_Icc] at hinner
    have hc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
    exact ⟨sInf C,sSup C,(show 0 < (l:ℝ) by exact_mod_cast hl).trans_le (le_csInf hc.nonempty hlo),
      (hinner hxC).1.trans (hinner hxC).2,
      hinner.antisymm (hc.Ioo_csInf_csSup_subset ⟨l,hlo⟩ ⟨u,hhi⟩)⟩

private theorem measurableSet_param_region {X : System} (F : BandFamily X) :
    MeasurableSet {z : (X.states × Phase) × ℝ | z.2 ∈ F.region z.1.1 z.1.2} := by
  have h := ((measurable_fst.prodMk measurable_snd).prodMk measurable_snd) (measurableSet_component_graph F)
  convert h using 1
  ext z
  change z.2 ∈ F.region z.1.1 z.1.2 ↔ z.2 ∈ connectedComponentIn (F.region z.1.1 z.1.2) z.2
  exact ⟨mem_connectedComponentIn, fun hz => connectedComponentIn_subset _ _ hz⟩

private theorem measurableSet_bounded {X : System} (F : BandFamily X) :
    MeasurableSet {z : X.states × Phase | BoundedComponents (F.region z.1 z.2)} := by
  simp_rw [bounded_iff_rat (isOpen_region F _ _), ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  apply ((measurable_id.prodMk (measurable_const (a := (q:ℝ)))) (measurableSet_param_region F)).imp
  simp only [ofPred_exists, ofPred_forall, ofPred_and]
  refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun u => (MeasurableSet.const _).inter ?_
  apply MeasurableSet.iInter
  intro r
  exact (((measurable_id.prodMk (measurable_const (a := (q:ℝ)))).prodMk (measurable_const (a := (r:ℝ))))
    (measurableSet_component_graph F)).imp (MeasurableSet.const _)

private theorem strict_iff_rat {O : Set ℝ} (ho : IsOpen O) (hb : BoundedComponents O) (w : ℝ → ℝ) :
    StrictComponentMeans O w ↔ ∀ q : ℚ, (q:ℝ) ∈ O →
      (∫ y in connectedComponentIn O (q:ℝ), (w y - 1/2)/y) < 0 := by
  constructor
  · intro hs q hq
    obtain ⟨a,b,ha,hab,hc⟩ := hb q hq
    rw [hc]
    exact hs q hq a b ha hab hc
  · intro hq x hx a b _ _ hc
    obtain ⟨q,hm⟩ := Rat.denseRange_cast.exists_mem_open ho.connectedComponentIn ⟨x,mem_connectedComponentIn hx⟩
    simpa only [← connectedComponentIn_eq hm, hc] using hq q (connectedComponentIn_subset _ _ hm)

private theorem measurableSet_bounded_strict {X : System} (F : BandFamily X)
    (w : X.states × ℝ × Phase → ℝ) (hw : Measurable w) :
    MeasurableSet {z : X.states × Phase | BoundedComponents (F.region z.1 z.2) ∧
      StrictComponentMeans (F.region z.1 z.2) (fun y => w (z.1,y,z.2))} := by
  let K (z : X.states × Phase) (q : ℚ) := connectedComponentIn (F.region z.1 z.2) (q:ℝ)
  have hK (q : ℚ) : MeasurableSet {z : (X.states × Phase) × ℝ | z.2 ∈ K z.1 q} :=
    ((measurable_fst.prodMk (measurable_const (a := (q:ℝ)))).prodMk measurable_snd) (measurableSet_component_graph F)
  have hi (q : ℚ) : Measurable fun z : X.states × Phase =>
      ∫ y in K z q, (w (z.1,y,z.2) - 1/2)/y := by
    have hf : Measurable (fun z : (X.states × Phase) × ℝ => (w (z.1.1,z.2,z.1.2) - 1/2)/z.2) := by fun_prop
    have h := (hf.indicator (hK q)).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert h.measurable using 1
    ext z
    exact (integral_indicator (isOpen_region F z.1 z.2).connectedComponentIn.measurableSet).symm
  have he : {z : X.states × Phase | BoundedComponents (F.region z.1 z.2) ∧
      StrictComponentMeans (F.region z.1 z.2) (fun y => w (z.1,y,z.2))} =
      {z | BoundedComponents (F.region z.1 z.2)} ∩
      {z | ∀ q : ℚ, (q:ℝ) ∈ F.region z.1 z.2 → (∫ y in K z q, (w (z.1,y,z.2) - 1/2)/y) < 0} := by
    ext z
    exact and_congr_right fun hb => strict_iff_rat (isOpen_region F z.1 z.2) hb _
  rw [he]
  apply (measurableSet_bounded F).inter
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun q =>
    ((measurable_id.prodMk (measurable_const (a := (q:ℝ)))) (measurableSet_param_region F)).imp
      (measurableSet_lt (hi q) measurable_const)

private theorem isOpen_eq_iff_rat_compacts {O U : Set ℝ} (ho : IsOpen O) (hu : IsOpen U) :
    O = U ↔ ∀ a b : ℚ, Icc (a:ℝ) b ⊆ O ↔ Icc (a:ℝ) b ⊆ U := by
  constructor
  · rintro rfl a b
    rfl
  · intro h
    have sub {S T : Set ℝ} (hs : IsOpen S)
        (hc : ∀ a b : ℚ, Icc (a:ℝ) b ⊆ S → Icc (a:ℝ) b ⊆ T) : S ⊆ T := by
      intro x hx
      obtain ⟨l,u,hx',hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hx)
      obtain ⟨a,hla,hax⟩ := exists_rat_btwn hx'.1
      obtain ⟨b,hxb,hbu⟩ := exists_rat_btwn hx'.2
      exact hc a b (fun y hy => hlu ⟨hla.trans_le hy.1,hy.2.trans_lt hbu⟩) ⟨hax.le,hxb.le⟩
    exact (sub ho fun a b => (h a b).mp).antisymm (sub hu fun a b => (h a b).mpr)

private theorem measurableSet_region_cov {X : System} (F : BandFamily X) (hstep : Measurable X.step) :
    MeasurableSet {z : X.states × Phase | F.region (X.step z.1) z.2 =
      (fun t : ℝ => 2*t) ⁻¹' F.region z.1 z.2} := by
  let D (t : ℝ) := 2*t
  have hD : Continuous D := by unfold D; fun_prop
  change MeasurableSet {z : X.states × Phase | F.region (X.step z.1) z.2 = D ⁻¹' F.region z.1 z.2}
  simp_rw [isOpen_eq_iff_rat_compacts (isOpen_region F _ _) ((isOpen_region F _ _).preimage hD),
    ← image_subset_iff, ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro b
  have hc := isCompact_Icc (a := (a:ℝ)) (b := (b:ℝ))
  exact ((hstep.prodMap measurable_id) (measurableSet_subset_region F hc.isSigmaCompact)).iff
    (measurableSet_subset_region F (hc.image hD).isSigmaCompact)

private theorem measurableSet_ae_section {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure B) [SFinite ν] {p : A × B → Prop} (hp : MeasurableSet {v | p v}) :
    MeasurableSet {a | ∀ᵐ b ∂ν, p (a,b)} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := ν) hp.compl) measurable_const

/-- Measurable disintegration of the component inequality in both orders. -/
theorem dyadic_component_averaging {X : System} (H : Measure Phase) [IsFiniteMeasure H]
    (F : BandFamily X) (w : X.states × ℝ × Phase → ℝ)
    (hstep : MeasurePreserving X.step (X.invariant : Measure X.states) X.invariant)
    (hF : F.Covariant H) (hW : WeightCovariant X H w) (hw : Measurable w) (h01 : ∀ v, w v ∈ Icc 0 1)
    (hprofile : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂H,
      BoundedComponents (F.region P s) ∧ StrictComponentMeans (F.region P s) (fun x => w (P,x,s)) ∧
        ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, x ∉ F.region P s → w (P,x,s) ≤ 1/2) :
    (∀ᵐ s ∂H, bandMean X w s ≤ 1/2) ∧
      ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂H, bandMean X w s = 1/2 →
        ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, x ∉ F.region P s ∧ w (P,x,s) = 1/2 := by
  let law : Measure X.states := X.invariant
  let E := ProbabilityTheory.expMeasure 1
  let : IsProbabilityMeasure E := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let v (z : (X.states × Phase) × ℝ) := w (z.1.1,z.2,z.1.2)
  have hv : Measurable v := hw.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hreg := measurableSet_param_region F
  have hphase := (Measure.ae_ae_comm (measurableSet_region_cov F hstep.measurable)).mp hF
  have hval : ∀ᵐ s ∂H, ∀ᵐ P ∂law, ∀ᵐ x ∂E, w (X.step P,x,s) = w (P,2*x,s) := by
    apply (Measure.ae_ae_comm (measurableSet_ae_section E (p := fun z : (X.states × Phase) × ℝ =>
      w (X.step z.1.1,z.2,z.1.2) = w (z.1.1,2*z.2,z.1.2)) ?_)).mp hW
    exact measurableSet_eq_fun (hw.comp ((hstep.measurable.comp measurable_fst.fst).prodMk
      (measurable_snd.prodMk measurable_fst.snd))) (hw.comp (by fun_prop))
  have hbs : ∀ᵐ s ∂H, ∀ᵐ P ∂law,
      BoundedComponents (F.region P s) ∧ StrictComponentMeans (F.region P s) (fun x => w (P,x,s)) :=
    (Measure.ae_ae_comm (measurableSet_bounded_strict F w hw)).mp
      (hprofile.mono fun _ hP => hP.mono fun _ hs => ⟨hs.1,hs.2.1⟩)
  have hout : ∀ᵐ s ∂H, ∀ᵐ P ∂law, ∀ᵐ x ∂E, x ∉ F.region P s → w (P,x,s) ≤ 1/2 :=
    (Measure.ae_ae_comm (measurableSet_ae_section E (hreg.compl.imp (measurableSet_le hv measurable_const)))).mp
      (hprofile.mono fun _ hP => hP.mono fun _ hs => hs.2.2)
  have hres : ∀ᵐ s ∂H, bandMean X w s ≤ 1/2 ∧ (bandMean X w s = 1/2 →
      ∀ᵐ P ∂law, ∀ᵐ x ∂E, x ∉ F.region P s ∧ w (P,x,s) = 1/2) := by
    filter_upwards [hphase,hval,hbs,hout] with s hs hws hB ho
    exact stationary_component_mean_bound F s hstep hs (hB.mono fun _ h => h.1)
      (hw.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) (fun q => h01 (q.1,q.2,s))
      hws (hB.mono fun _ h => h.2) ho
  refine ⟨hres.mono fun _ h => h.1, ?_⟩
  have hm : Measurable (bandMean X w) := by
    change Measurable (fun s => ∫ z : X.states × ℝ, w (z.1,z.2,s) ∂law.prod logBand)
    have hm' : Measurable (fun z : Phase × (X.states × ℝ) => w (z.2.1,z.2.2,z.1)) :=
      hw.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
    let : IsProbabilityMeasure logBand := logBand_probability
    exact hm'.stronglyMeasurable.integral_prod_right'.measurable
  apply (Measure.ae_ae_comm ((measurableSet_eq_fun (hm.comp measurable_snd) measurable_const).imp
    (measurableSet_ae_section E (hreg.compl.inter (measurableSet_eq_fun hv measurable_const))))).mpr
  filter_upwards [hres] with s hs
  by_cases he : bandMean X w s = 1/2
  · exact (hs.2 he).mono fun _ h _ => h
  · exact .of_forall fun _ h => (he h).elim

end
end Submission.Obl.E197__dyadic_component_averaging_rigidity
