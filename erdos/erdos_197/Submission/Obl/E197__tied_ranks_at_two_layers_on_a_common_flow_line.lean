import Submission.Lib.RankedDilation
import Submission.Lib.LayerTileRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections

namespace Submission.Obl.E197__tied_ranks_at_two_layers_on_a_common_flow_line

open MeasureTheory MeasureTheory.Measure Filter Set ProbabilityTheory Function
open Submission.Lib.RankedDilation Submission.Lib.LayerTileRanks
open Submission.Lib.OrdinaryResidueCells (isAddHaarMeasure_comap_subgroupCoe measurePreserving_subtype_coe_comap_of_ae_mem)
open Submission.Obl.E197__half_arc_at_two_varying_ranks
noncomputable section

private def supported (m : Model) (c : Bool) (p : ℝ × Phase) : Prop :=
  0 < p.1 ∧ 0 < weight m.law m.haar c p

private def kept (m : Model) (c : Bool) (a b d : ℝ × Phase) : Prop :=
  supported m c a → supported m c b → supported m c d →
    phaseRank m c a = phaseRank m c b → phaseRank m c d = phaseRank m c a

private theorem measurableSet_supported (m : Model) (c : Bool) :
    MeasurableSet {p | supported m c p} :=
  (measurable_fst (measurableSet_Ioi (a := (0:ℝ)))).inter
    (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_phaseWeight m c))

private theorem measurableSet_kept {X : Type*} [MeasurableSpace X] (m : Model) (c : Bool)
    {a b d : X → ℝ × Phase} (ha : Measurable a) (hb : Measurable b) (hd : Measurable d) :
    MeasurableSet {p | kept m c (a p) (b p) (d p)} := by
  let S := measurableSet_supported m c
  let R := measurable_phaseRank m c
  exact (ha S).imp ((hb S).imp ((hd S).imp
    ((measurableSet_eq_fun (R.comp ha) (R.comp hb)).imp (measurableSet_eq_fun (R.comp hd) (R.comp ha)))))

/-- A fixed pair of translations can move both real and angular coordinates. The
rank has no atoms on the supported part of real times Haar, so the strong section
comparison applies after translation in this product group. -/
theorem ae_mixed_translates {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) (A B : ℝ × Phase) (hA : A.2 ∈ m.group) (hB : B.2 ∈ m.group) :
    ∀ᵐ p ∂(volume : Measure ℝ).prod m.haar,
      kept m c (p+A) (p+B) (p+progressionReflection A B) := by
  obtain ⟨_,_,hclosed,_,hmass,hsupp,hinv,_,_,_,hbase,_,_⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : CompactSpace m.group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → AddCircle (1 : ℝ)))
  let : SecondCountableTopology m.group := TopologicalSpace.Subtype.secondCountableTopology _
  let H := m.haar.comap ((↑) : m.group → Phase)
  let : H.IsAddHaarMeasure := isAddHaarMeasure_comap_subgroupCoe m.group hclosed m.haar hsupp hinv
  have hc : MeasurePreserving ((↑) : m.group → Phase) H m.haar :=
    measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet hsupp
  let domain := (volume : Measure ℝ).prod H
  let baseMeasure := (volume : Measure ℝ).prod m.haar
  let g : ℝ × m.group → ℝ × Phase := Prod.map id ((↑) : m.group → Phase)
  have hg : MeasurePreserving g domain baseMeasure := (MeasurePreserving.id volume).prod hc
  let site (a : ℝ × Phase) (z : ℝ × m.group) := g z+a
  have hsite (a : ℝ × Phase) (ha : a.2 ∈ m.group) : MeasurePreserving (site a) domain baseMeasure := by
    have hv : MeasurePreserving (fun p : Phase ↦ p+a.2) m.haar m.haar :=
      ⟨measurable_add_const _, by simpa only [add_comm a.2] using hinv a.2 ha⟩
    exact ((measurePreserving_add_right volume a.1).prod hv).comp hg
  let D := progressionReflection A B
  have hD : D.2 ∈ m.group := m.group.sub_mem (m.group.add_mem hB hB) hA
  have href (z q : ℝ × m.group) :
      progressionReflection (site A z) (site B q) = site D (progressionReflection z q) := by
    change (g q+B)+(g q+B)-(g z+A) = (g q+g q-g z)+(B+B-A)
    abel
  let ray := Ioi (0:ℝ) ×ˢ (univ : Set Phase)
  have hray : MeasurableSet ray := measurableSet_Ioi.prod .univ
  have hrestrict : (volume.restrict (Ioi (0:ℝ))).prod m.haar = baseMeasure.restrict ray := restrict_prod_eq_prod_univ _
  obtain ⟨hgraph, htest⟩ := ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c
  let S (a : ℝ × Phase) := (site a) ⁻¹' {p | supported m c p}
  let R (a : ℝ × Phase) := phaseRank m c ∘ site a
  have hS (a : ℝ × Phase) : MeasurableSet (S a) :=
    (hg.measurable.add_const a) (measurableSet_supported m c)
  have hR (a : ℝ × Phase) : Measurable (R a) := (measurable_phaseRank m c).comp (hg.measurable.add_const a)
  have hlevel (a : ℝ × Phase) (ha : a.2 ∈ m.group) (b : ℝ × Phase) (v : ℝ) :
      domain {p ∈ S a ∩ S b | R a p = v ∧ R b p = v} = 0 := by
    have hatom := map_snd_phaseColourLaw_apply_singleton hm.1 c v
    rw [map_snd_phaseColourLaw] at hatom
    have h := (ae_expMeasure_prod_iff m.haar one_pos).mp (ae_phaseRank_ne c hbase v hatom hgraph)
    rw [hrestrict, ae_restrict_iff' hray] at h
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(hsite a ha).quasiMeasurePreserving.ae h] with p hp hmem
    exact hp ⟨hmem.1.1.1,mem_univ _⟩ hmem.1.1.2 hmem.2.1
  have hind := (ae_expMeasure_prod_prod_iff m.haar one_pos).mp htest
  rw [hrestrict, Measure.prod_restrict, ae_restrict_iff' (hray.prod hray)] at hind
  have hind' : ∀ᵐ z ∂domain.prod domain, z.1 ∈ S A → z.2 ∈ S B → progressionReflection z.1 z.2 ∈ S D →
      R B z.2 ∉ uIoo (R A z.1) (R D (progressionReflection z.1 z.2)) := by
    filter_upwards [((hsite A hA).prod (hsite B hB)).quasiMeasurePreserving.ae hind]
      with z hz hx hy hd
    have hz' := hz ⟨⟨hx.1,mem_univ _⟩,⟨hy.1,mem_univ _⟩⟩
    dsimp only [Prod.map_fst, Prod.map_snd] at hz'
    rw [href] at hz'
    exact hz' hd.1 hx.2 hy.2 hd.2
  have h := ae_isExtremalOrConstant_of_ae_independent_reflection domain (hS A) (hS B) (hS D)
    (hR A) (hR B) (hR D) (hlevel A hA B) (hlevel B hB D) hind'
  change ∀ᵐ p ∂baseMeasure, kept m c (p+A) (p+B) (p+D)
  rw [← hg.map_eq]
  apply (ae_map_iff hg.measurable.aemeasurable
    (measurableSet_kept m c (measurable_add_const A) (measurable_add_const B) (measurable_add_const D))).mpr
  filter_upwards [h] with p hp hx hy hd heq
  rcases hp hx hy hd with h | h | h
  · exact (h.1.trans h.2).symm
  · exact False.elim (h.1.ne heq.symm)
  · exact False.elim (h.1.ne heq)

private theorem phaseRank_of_hasRank {m : Model} {c : Bool} {p : ℝ × Phase} {r : ℝ}
    (h : HasRank m c p r) : phaseRank m c p = r := by
  let : IsFiniteMeasure (layerRanks m.law c) := ((m.law : Measure Entry).restrict _).isFiniteMeasure_map _
  change ∫ t, t ∂(layerRanks m.law c).condKernel p = r
  rw [h.2, integral_dirac]

/-- Almost every origin tests independent source layers and independent flow times,
with the same rank at the third site whenever the first two supported ranks tie. -/
theorem ae_tiesOnLine {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (hm : m.Full e) (u : ℝ →+ Phase) (hu : Continuous u) (hG : ∀ t, u t ∈ m.group) :
    ∀ᵐ p ∂m.haar, TiesOnLine m u p := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let base := (volume : Measure ℝ).prod m.haar
  apply ae_all_iff.mpr
  intro c
  let A (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × Phase := (z.1.1, u z.2.1)
  let B (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × Phase := (z.1.2, u z.2.2)
  have ha : Measurable A := measurable_fst.fst.prodMk (hu.measurable.comp measurable_snd.fst)
  have hb : Measurable B := measurable_fst.snd.prodMk (hu.measurable.comp measurable_snd.snd)
  have hsection : ∀ᵐ q ∂base, ∀ᵐ z ∂plane.prod plane,
      kept m c (q+A z) (q+B z) (q+progressionReflection (A z) (B z)) := by
    have hmeas : MeasurableSet {v : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × Phase) |
        kept m c (v.2+A v.1) (v.2+B v.1) (v.2+progressionReflection (A v.1) (B v.1))} :=
      measurableSet_kept m c (measurable_snd.add (ha.comp measurable_fst))
        (measurable_snd.add (hb.comp measurable_fst))
        (measurable_snd.add (((hb.add hb).sub ha).comp measurable_fst))
    apply (Measure.ae_ae_comm hmeas).mp
    exact Eventually.of_forall (fun z ↦ ae_mixed_translates he hm c (A z) (B z) (hG _) (hG _))
  have hphases := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsection)
  filter_upwards [hphases] with p hp
  obtain ⟨a,ha⟩ := hp.exists
  have hfixed := Measure.ae_ae_of_ae_prod ha
  have hxy := (measurePreserving_add_right plane (-a,-a)).quasiMeasurePreserving.ae hfixed
  filter_upwards [hxy] with xy hxy hx hy hz
  filter_upwards [hxy] with t ht r r' h₁ h₂ h₃
  let z := (xy+(-a,-a),t)
  change kept m c ((a,p)+A z) ((a,p)+B z) ((a,p)+progressionReflection (A z) (B z)) at ht
  have hfirst : (a,p)+A z = (xy.1,p+u t.1) := Prod.ext (by change a+(xy.1+-a)=_; ring) rfl
  have hmid : (a,p)+B z = (xy.2,p+u t.2) := Prod.ext (by change a+(xy.2+-a)=_; ring) rfl
  have hlast : (a,p)+progressionReflection (A z) (B z) = (2*xy.2-xy.1,p+u (2*t.2-t.1)) := by
    apply Prod.ext
    · change a+((xy.2+-a)+(xy.2+-a)-(xy.1+-a)) = 2*xy.2-xy.1
      ring
    · change p+(u t.2+u t.2-u t.1) = p+u (2*t.2-t.1)
      rw [two_mul,map_sub,map_add]
  rw [hfirst,hmid,hlast] at ht
  have hR := ht ⟨hx,h₁.1⟩ ⟨hy,h₂.1⟩ ⟨hz,h₃.1⟩
    ((phaseRank_of_hasRank h₁).trans (phaseRank_of_hasRank h₂).symm)
  exact ((phaseRank_of_hasRank h₃).symm.trans hR).trans (phaseRank_of_hasRank h₁)

end
end Submission.Obl.E197__tied_ranks_at_two_layers_on_a_common_flow_line

open MeasureTheory
open Submission.Lib.RankedDilation Submission.Lib.LayerTileRanks
open Submission.Obl.E197__tied_ranks_at_two_layers_on_a_common_flow_line

theorem Submission.E197.tied_ranks_at_two_layers_on_a_common_flow_line :
    ∀ (e : Bool → ℕ → ℕ) (m : Model), AvoidingPartition e → m.Full e →
      ∀ u : ℝ →+ Phase, Continuous u → (∀ t : ℝ, u t ∈ m.group) →
        ∀ᵐ p ∂m.haar, TiesOnLine m u p :=
  fun _ _ he hm u hu himage ↦ ae_tiesOnLine he hm u hu himage
