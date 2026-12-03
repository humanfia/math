import Submission.Obl.E197__ordinary_rank_sections_reflection.Orbits
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open scoped ENNReal
noncomputable section

local instance : SecondCountableTopology (AddCircle (1:ℝ)) := EMetric.secondCountable_of_sigmaCompact _
local instance (m : Model) : SecondCountableTopology m.group := TopologicalSpace.Subtype.secondCountableTopology _

local instance (m : Model) : SecondCountableTopology (ordinaryKernel m) := TopologicalSpace.Subtype.secondCountableTopology _

def occupied (m : Model) (c : Bool) : Set Base :=
  {u | 0 < u.1 ∧ 0 < weight m.law m.haar c u}

def tieRule (m : Model) (c : Bool) (a b d : Base) : Prop :=
  a ∈ occupied m c → b ∈ occupied m c → d ∈ occupied m c →
    phaseRank m c a = phaseRank m c b → phaseRank m c d = phaseRank m c b

theorem measurableSet_occupied (m : Model) (c : Bool) : MeasurableSet (occupied m c) := by
  change MeasurableSet ({z : Base | (0:ℝ) < z.1} ∩ {z | (0:ℝ) < weight m.law m.haar c z})
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const (measurable_phaseWeight m c))

theorem measurableSet_tieRule {α : Type*} [MeasurableSpace α] (m : Model) (c : Bool)
    {a b d : α → Base} (ha : Measurable a) (hb : Measurable b) (hd : Measurable d) :
    MeasurableSet {z | tieRule m c (a z) (b z) (d z)} := by
  have hs := measurableSet_occupied m c
  have hr := measurable_phaseRank m c
  exact (ha hs).imp ((hb hs).imp ((hd hs).imp ((measurableSet_eq_fun (hr.comp ha)
    (hr.comp hb)).imp (measurableSet_eq_fun (hr.comp hd) (hr.comp hb)))))

/-- Translating all base coordinates preserves the independent progression test.
The positive real support moves with each of the three sites. -/
theorem tieRule_translates {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) (a b : ℝ × m.group) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (groupMeasure m),
      tieRule m c (liftBase m (z+a)) (liftBase m (z+b)) (liftBase m (z+(b+b-a))) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : CompactSpace m.group := isCompact_iff_compactSpace.mp hm.1.2.2.1.isCompact
  let : (groupMeasure m).IsAddHaarMeasure := group_invariant hm.1
  let V := (volume : Measure ℝ).prod (groupMeasure m)
  let M := (volume : Measure ℝ).prod m.haar
  let site (s z : ℝ × m.group) := liftBase m (z+s)
  have hlift : MeasurePreserving (liftBase m) V M :=
    (MeasurePreserving.id _).prod (group_preserving hm.1)
  have hp (s : ℝ × m.group) : MeasurePreserving (site s) V M :=
    hlift.comp (measurePreserving_add_right V s)
  let S (s) := (site s) ⁻¹' occupied m c
  let R (s) := phaseRank m c ∘ site s
  have hS (s) : MeasurableSet (S s) := (hp s).measurable (measurableSet_occupied m c)
  have hR (s) : Measurable (R s) := (measurable_phaseRank m c).comp (hp s).measurable
  let pos := Ioi (0 : ℝ) ×ˢ (univ : Set Phase)
  have hpos : MeasurableSet pos := measurableSet_Ioi.prod .univ
  have hres : (volume.restrict (Ioi (0:ℝ))).prod m.haar = M.restrict pos :=
    restrict_prod_eq_prod_univ _
  obtain ⟨hatomic,hind⟩ := ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c
  have htie (s t : ℝ × m.group) (v : ℝ) :
      V {z ∈ S s ∩ S t | R s z = v ∧ R t z = v} = 0 := by
    have hv := map_snd_phaseColourLaw_apply_singleton hm.1 c v
    rw [map_snd_phaseColourLaw] at hv
    have hne := (ae_expMeasure_prod_iff m.haar one_pos).mp
      (ae_phaseRank_ne c hm.1.2.2.2.2.2.2.2.2.2.2.1 v hv hatomic)
    rw [hres, ae_restrict_iff' hpos] at hne
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(hp s).quasiMeasurePreserving.ae hne] with z hz hmem
    exact hz ⟨hmem.1.1.1, mem_univ _⟩ hmem.1.1.2 hmem.2.1
  have hprod := (ae_expMeasure_prod_prod_iff m.haar one_pos).mp hind
  rw [hres, Measure.prod_restrict, ae_restrict_iff' (hpos.prod hpos)] at hprod
  have transform (u v : ℝ × m.group) :
      progressionReflection (site a u) (site b v) =
        site (b+b-a) (progressionReflection u v) := by
    apply Prod.ext
    · change (v.1+b.1)+(v.1+b.1)-(u.1+a.1) = (v.1+v.1-u.1)+(b.1+b.1-a.1)
      abel
    · change ((v.2:Phase)+b.2)+((v.2:Phase)+b.2)-((u.2:Phase)+a.2) =
        ((v.2:Phase)+v.2-u.2)+((b.2:Phase)+b.2-a.2)
      abel
  have htest : ∀ᵐ z ∂V.prod V, z.1 ∈ S a → z.2 ∈ S b →
      progressionReflection z.1 z.2 ∈ S (b+b-a) →
      R b z.2 ∉ uIoo (R a z.1) (R (b+b-a) (progressionReflection z.1 z.2)) := by
    filter_upwards [((hp a).prod (hp b)).quasiMeasurePreserving.ae hprod] with z hz ha hb hd
    have hx := hz ⟨⟨ha.1, mem_univ _⟩, ⟨hb.1, mem_univ _⟩⟩
    let u := site a z.1
    let v := site b z.2
    change 0 < (progressionReflection u v).1 → 0 < weight m.law m.haar c u →
      0 < weight m.law m.haar c v → 0 < weight m.law m.haar c (progressionReflection u v) →
      phaseRank m c v ∉ uIoo (phaseRank m c u) (phaseRank m c (progressionReflection u v)) at hx
    have eq := transform z.1 z.2
    change progressionReflection u v = _ at eq
    rw [eq] at hx
    exact hx hd.1 ha.2 hb.2 hd.2
  have hdiag := ae_isExtremalOrConstant_of_ae_independent_reflection V
    (hS a) (hS b) (hS (b+b-a)) (hR a) (hR b) (hR (b+b-a))
    (htie a b) (htie b (b+b-a)) htest
  filter_upwards [hdiag] with z hz ha hb hd heq
  rcases hz ha hb hd with h | h | h
  · exact h.2.symm
  · exact (h.1.ne heq.symm).elim
  · exact (h.1.ne heq).elim

abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

/-- The first real coordinate is the middle site. The first kernel coordinate is
the site carrying the possibly different rank. -/
def fibreRule (m : Model) (c : Bool) (v : m.group) (xy : ℝ × ℝ)
    (q : ordinaryKernel m × ordinaryKernel m) : Prop :=
  tieRule m c (xy.2,(v : Phase) + (q.2+q.2-q.1 : ordinaryKernel m))
    (xy.1,(v : Phase) + q.2) (2*xy.1-xy.2,(v : Phase) + q.1)

theorem measurableSet_fibreRule {α : Type*} [MeasurableSpace α] (m : Model) (c : Bool)
    {v : α → m.group} {xy : α → ℝ × ℝ} {q : α → ordinaryKernel m × ordinaryKernel m}
    (hv : Measurable v) (hxy : Measurable xy) (hq : Measurable q) :
    MeasurableSet {z | fibreRule m c (v z) (xy z) (q z)} := by
  apply measurableSet_tieRule
  · exact hxy.snd.prodMk ((measurable_subtype_coe.comp hv).add
      (measurable_subtype_coe.comp ((hq.snd.add hq.snd).sub hq.fst)))
  · exact hxy.fst.prodMk ((measurable_subtype_coe.comp hv).add (measurable_subtype_coe.comp hq.snd))
  · exact ((measurable_const.mul hxy.fst).sub hxy.snd).prodMk
      ((measurable_subtype_coe.comp hv).add (measurable_subtype_coe.comp hq.fst))

theorem ae_fibreRule {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) (ν : Measure (ordinaryKernel m)) [IsProbabilityMeasure ν] :
    ∀ᵐ v ∂groupMeasure m, ∀ᵐ xy ∂plane, ∀ᵐ t ∂ν, ∀ᵐ k ∂ν, fibreRule m c v xy (t,k) := by
  let : IsProbabilityMeasure (groupMeasure m) :=
    Submission.Lib.OrdinaryResidueCells.isProbabilityMeasure_comap_haar hm.1
  let G := groupMeasure m
  let V := (volume : Measure ℝ).prod G
  let K := ordinaryKernel m
  have hfixed (δ : ℝ) (q : K × K) : ∀ᵐ z ∂V, fibreRule m c z.2 (z.1,z.1+δ) q := by
    let a : ℝ × m.group := (δ,kernelInclusion m (q.2+q.2-q.1))
    let b : ℝ × m.group := (0,kernelInclusion m q.2)
    have hc : b+b-a = (-δ,kernelInclusion m q.1) := by
      apply Prod.ext
      · change 0+0-δ = -δ
        simp
      · apply Subtype.ext
        change (q.2:Phase)+q.2-((q.2:Phase)+q.2-q.1) = (q.1:Phase)
        abel
    filter_upwards [tieRule_translates he hm c a b] with z hz
    rw [hc] at hz
    change tieRule m c (z.1+δ,(z.2 : Phase)+(q.2+q.2-q.1 : ordinaryKernel m))
      (z.1+0,(z.2 : Phase)+q.2) (z.1+(-δ),(z.2 : Phase)+q.1) at hz
    simpa only [fibreRule, add_zero, show 2*z.1-(z.1+δ)=z.1+(-δ) by ring] using hz
  have hpair (q : K × K) : ∀ᵐ u : m.group × (ℝ × ℝ) ∂G.prod plane,
      fibreRule m c u.1 u.2 q := by
    have hvar : ∀ᵐ z ∂V, ∀ᵐ δ : ℝ ∂volume, fibreRule m c z.2 (z.1,z.1+δ) q := by
      apply (Measure.ae_ae_comm (μ := volume) (ν := V)
        (p := fun δ z ↦ fibreRule m c z.2 (z.1,z.1+δ) q) ?_).mp
      · exact .of_forall fun δ ↦ hfixed δ q
      · exact measurableSet_fibreRule m c measurable_snd.snd
          (measurable_snd.fst.prodMk (measurable_snd.fst.add measurable_fst)) measurable_const
    have hvar' : ∀ᵐ v ∂G, ∀ᵐ y : ℝ ∂volume, ∀ᵐ δ : ℝ ∂volume, fibreRule m c v (y,y+δ) q :=
      Measure.ae_ae_of_ae_prod (p := fun z : m.group × ℝ ↦
        ∀ᵐ δ : ℝ ∂volume, fibreRule m c z.1 (z.2,z.2+δ) q)
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hvar)
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_fibreRule m c measurable_fst measurable_snd measurable_const)).mpr
    filter_upwards [hvar'] with v hv
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_fibreRule m c measurable_const measurable_id measurable_const)).mpr
    filter_upwards [hv] with y hy
    have hf := measurePreserving_add_left (volume : Measure ℝ) y
    change ∀ᵐ w : ℝ ∂volume, fibreRule m c v (y,w) q
    rw [← hf.map_eq]
    exact (ae_map_iff hf.measurable.aemeasurable
      (measurableSet_fibreRule m c measurable_const (measurable_const.prodMk measurable_id)
        measurable_const)).mpr hy
  have hall : ∀ᵐ u : m.group × (ℝ × ℝ) ∂G.prod plane, ∀ᵐ q ∂ν.prod ν,
      fibreRule m c u.1 u.2 q := by
    apply (Measure.ae_ae_comm (μ := ν.prod ν) (ν := G.prod plane)
      (p := fun q u ↦ fibreRule m c u.1 u.2 q)
      (measurableSet_fibreRule m c measurable_snd.fst measurable_snd.snd measurable_fst)).mp
    exact .of_forall hpair
  filter_upwards [Measure.ae_ae_of_ae_prod (p := fun u : m.group × (ℝ × ℝ) ↦
    ∀ᵐ q ∂ν.prod ν, fibreRule m c u.1 u.2 q) hall] with v hv
  exact hv.mono fun xy hxy ↦ Measure.ae_ae_of_ae_prod (p := fibreRule m c v xy) hxy

end
end Submission.Obl.E197__ordinary_rank_sections_reflection
