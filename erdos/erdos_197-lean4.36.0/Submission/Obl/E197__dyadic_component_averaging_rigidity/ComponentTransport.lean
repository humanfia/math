import Submission.Lib.DyadicSections
import Submission.Obl.E197__dyadic_component_averaging_rigidity.MassTransport

/-!
Jointly measurable component averages for the retained system. The real measure on
a component is logarithmic volume, with the fundamental dyadic band normalized to a
probability measure.
-/

open MeasureTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.ResidueMeans Submission.Lib.DyadicSections
open scoped ENNReal Topology

namespace Submission.Obl.E197__dyadic_component_averaging_rigidity

noncomputable section

private local instance : SigmaFinite logarithmicVolume := by
  unfold logarithmicVolume
  infer_instance

/-- The normalized law used for the band mean is logarithmic volume on the fundamental
interval, divided by its mass. -/
theorem logBand_eq_restrict_logarithmicVolume :
    logBand = ENNReal.ofReal (Real.log 2)⁻¹ • logarithmicVolume.restrict (Ioc (1:ℝ) 2) := by
  have hpow : Measurable (fun t : ℝ => (2:ℝ)^t) := by fun_prop
  let : IsFiniteMeasure logBand := by
    unfold logBand
    exact (volume.restrict _).isFiniteMeasure_map _
  apply Measure.ext_of_Iic
  intro z
  rw [logBand, Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.map_apply hpow measurableSet_Iic,
    Measure.restrict_apply (hpow measurableSet_Iic), smul_apply,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hz : z ≤ 1
  · have h₁ : (fun t : ℝ => (2:ℝ)^t) ⁻¹' Iic z ∩ Ioc 0 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, ht', -⟩
      exact (Real.one_lt_rpow (by norm_num) ht').not_ge ((show (2:ℝ)^t ≤ z from ht).trans hz)
    have h₂ : Iic z ∩ Ioc (1:ℝ) 2 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht => ht.2.1.not_ge (ht.1.trans hz)
    simp [h₁, h₂]
  · have hpos : 0 < z := by linarith
    let u := min 2 z
    have hu : 1 ≤ u := le_min (by norm_num) (le_of_not_ge hz)
    have h₂ : Iic z ∩ Ioc (1:ℝ) 2 = Ioc 1 u := by
      ext t
      simp [u, and_comm, and_left_comm]
    have h₁ : (fun t : ℝ => (2:ℝ)^t) ⁻¹' Iic z ∩ Ioc 0 1 = Ioc 0 (Real.logb 2 u) := by
      ext t
      change ((2:ℝ)^t ≤ z ∧ 0 < t ∧ t ≤ 1) ↔ 0 < t ∧ t ≤ Real.logb 2 u
      rw [Real.le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le zero_lt_one hu)]
      have he : (2:ℝ)^t ≤ 2 ↔ t ≤ 1 := by
        simpa using (Real.rpow_le_rpow_left_iff (x := (2:ℝ)) (y := t) (z := (1:ℝ)) (by norm_num))
      simp [u, he, and_comm, and_assoc]
    rw [h₁, h₂, Real.volume_Ioc, sub_zero, logarithmicVolume_Ioc zero_lt_one hu, div_one,
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.logb, div_eq_mul_inv, mul_comm]

/-- Membership in the same component is jointly measurable in the retained state, the
ordinary residue and both real coordinates. -/
theorem measurableSet_same_band_component {X : System} (F : BandFamily X) :
    MeasurableSet {q : (X.states × Phase) × ℝ × ℝ |
      q.2.2 ∈ connectedComponentIn (F.region q.1.1 q.1.2) q.2.1} := by
  exact ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)) (measurableSet_component_graph F)

private local instance : NullSingletonClass logarithmicVolume := by
  unfold logarithmicVolume
  infer_instance

theorem ae_logarithmicVolume_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂logarithmicVolume, p x) ↔ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x := by
  rw [logarithmicVolume, ae_withDensity_iff (by fun_prop), ae_restrict_iff' measurableSet_Ioi]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, inv_pos, mem_Ioi]

private theorem logarithmicVolume_restrict_pos :
    logarithmicVolume.restrict (Ioi (0 : ℝ)) = logarithmicVolume :=
  Measure.restrict_eq_self_of_ae_mem (ae_logarithmicVolume_iff.mpr (ae_restrict_mem measurableSet_Ioi))

private theorem logmass_component {O : Set ℝ} (hb : BoundedComponents O) {x : ℝ} (hx : x ∈ O) :
    logarithmicVolume (connectedComponentIn O x) ≠ 0 ∧
      logarithmicVolume (connectedComponentIn O x) ≠ ∞ := by
  obtain ⟨a,b,ha,hab,hc⟩ := hb x hx
  rw [hc, measure_congr Ioo_ae_eq_Ioc, logarithmicVolume_Ioc ha hab.le]
  exact ⟨(ENNReal.ofReal_pos.mpr (Real.log_pos ((one_lt_div ha).mpr hab))).ne', ENNReal.ofReal_ne_top⟩

/-- Uniform logarithmic density on the connected component containing the source. -/
def componentDensity (O : Set ℝ) (x y : ℝ) : ℝ≥0∞ :=
  (connectedComponentIn O x).indicator (fun _ => (logarithmicVolume (connectedComponentIn O x))⁻¹) y

private theorem componentDensity_symm (O : Set ℝ) (x y : ℝ) :
    componentDensity O x y = componentDensity O y x := by
  have hs {a b : ℝ} (hb : b ∈ connectedComponentIn O a) : a ∈ connectedComponentIn O b := by
    rw [← connectedComponentIn_eq hb]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨b,hb⟩)
  by_cases hy : y ∈ connectedComponentIn O x
  · unfold componentDensity
    rw [indicator_of_mem hy, indicator_of_mem (hs hy), connectedComponentIn_eq hy]
  · simp [componentDensity, indicator_of_notMem hy, indicator_of_notMem (mt hs hy)]

private theorem measurable_componentDensity {X : System} (F : BandFamily X) (s : Phase) :
    Measurable (fun q : X.states × ℝ × ℝ => componentDensity (F.region q.1 s) q.2.1 q.2.2) := by
  have hm : MeasurableSet {q : (X.states × ℝ) × ℝ |
      q.2 ∈ connectedComponentIn (F.region q.1.1 s) q.1.2} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_const |>.prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (measurableSet_same_band_component F)
  have hl : Measurable (fun q : X.states × ℝ => logarithmicVolume (connectedComponentIn (F.region q.1 s) q.2)) :=
    measurable_measure_prodMk_left hm
  have hc := (hl.inv.comp measurable_fst).indicator hm
  exact hc.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

private theorem lintegral_componentDensity {O : Set ℝ} (hO : IsOpen O) (hb : BoundedComponents O) (x : ℝ) :
    (∫⁻ y, componentDensity O x y ∂logarithmicVolume) = O.indicator (fun _ => 1) x := by
  by_cases hx : x ∈ O
  · have h := logmass_component hb hx
    rw [indicator_of_mem hx]
    unfold componentDensity
    rw [lintegral_indicator hO.connectedComponentIn.measurableSet, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h.1 h.2]
  · simp [componentDensity, connectedComponentIn_eq_empty hx, hx]

private theorem componentDensity_double {O : Set ℝ} (hO : IsOpen O) (x y : ℝ) :
    componentDensity ((fun t : ℝ => 2*t) ⁻¹' O) x y = componentDensity O (2*x) (2*y) := by
  let d := Homeomorph.mulLeft₀ (2:ℝ) (by norm_num)
  let V := d ⁻¹' O
  have hc : connectedComponentIn V x = d ⁻¹' connectedComponentIn O (d x) := by
    by_cases hx : x ∈ V
    · have h := d.image_connectedComponentIn hx
      rw [show d '' V = O from d.image_preimage O] at h
      exact (d.preimage_image (connectedComponentIn V x)).symm.trans (congrArg (d ⁻¹' ·) h)
    · have hd : d x ∉ O := hx
      simp [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hd]
  have hm : logarithmicVolume (connectedComponentIn V x) =
      logarithmicVolume (connectedComponentIn O (d x)) := by
    rw [hc]
    exact measurePreserving_double_logarithmicVolume.measure_preimage hO.connectedComponentIn.measurableSet.nullMeasurableSet
  change componentDensity V x y = componentDensity O (d x) (d y)
  unfold componentDensity
  rw [hm, hc]
  rfl

private theorem measurableSet_mem_region {X : System} (F : BandFamily X) (s : Phase) :
    MeasurableSet {q : X.states × ℝ | q.2 ∈ F.region q.1 s} := by
  have h := ((measurable_fst.prodMk (measurable_const (a := s))).prodMk
    (measurable_snd.prodMk measurable_snd)) (measurableSet_same_band_component F)
  convert h using 1
  ext q
  change q.2 ∈ F.region q.1 s ↔ q.2 ∈ connectedComponentIn (F.region q.1 s) q.2
  exact ⟨mem_connectedComponentIn, fun hq => connectedComponentIn_subset _ _ hq⟩

private theorem measurable_component_average {X : System} (F : BandFamily X) (s : Phase)
    {f : X.states × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : X.states × ℝ =>
      ∫⁻ y, componentDensity (F.region q.1 s) q.2 y * f (q.1,y) ∂logarithmicVolume := by
  apply Measurable.lintegral_prod_right
  exact ((measurable_componentDensity F s).comp
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- For each ordinary residue whose open region scales with the state, replacing a
covariant test by its logarithmic average on each component preserves its contribution
to the invariant band mean. -/
theorem lintegral_stationary_component_average {X : System} (F : BandFamily X) (s : Phase)
    (hstep : MeasurePreserving X.step (X.invariant : Measure X.states) X.invariant)
    (hcov : ∀ᵐ P ∂(X.invariant : Measure X.states),
      F.region (X.step P) s = (fun z : ℝ => 2*z) ⁻¹' F.region P s)
    (hb : ∀ᵐ P ∂(X.invariant : Measure X.states), BoundedComponents (F.region P s))
    {f : X.states × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfcov : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ x ∂logarithmicVolume,
      f (X.step P,x) = f (P,2*x)) :
    (∫⁻ q : X.states × ℝ, ∫⁻ y, componentDensity (F.region q.1 s) q.2 y * f (q.1,y)
      ∂logarithmicVolume ∂(X.invariant : Measure X.states).prod logBand) =
      ∫⁻ q : X.states × ℝ, (F.region q.1 s).indicator (fun y => f (q.1,y)) q.2
        ∂(X.invariant : Measure X.states).prod logBand := by
  let law : Measure X.states := X.invariant
  let L := logarithmicVolume
  let D (q : X.states × ℝ × ℝ) := componentDensity (F.region q.1 s) q.2.1 q.2.2 * f (q.1,q.2.2)
  have hD : Measurable D := (measurable_componentDensity F s).mul
    (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let d := (Homeomorph.mulLeft₀ (2:ℝ) (by norm_num)).toMeasurableEquiv
  have hhalf : MeasurePreserving (fun t : ℝ => t/2) L L := by
    have hd (t : ℝ) : d.symm t = t/2 := by change (2:ℝ)⁻¹ * t = _; ring
    simpa only [← hd] using measurePreserving_double_logarithmicVolume.symm d
  have hequiv : ∀ᵐ q ∂law.prod (L.prod L), D (X.step q.1, q.2.1/2, q.2.2/2) = D q := by
    have hT : Measurable (fun q : X.states × ℝ × ℝ => (X.step q.1, q.2.1/2, q.2.2/2)) :=
      (hstep.measurable.comp measurable_fst).prodMk (by fun_prop)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hD.comp hT) hD)).2
    filter_upwards [hcov.and hfcov] with P hP
    have hfun := hhalf.quasiMeasurePreserving.ae hP.2
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hfun] with z hz
    change componentDensity (F.region (X.step P) s) (z.1/2) (z.2/2) * f (X.step P, z.2/2) = _
    rw [hP.1, componentDensity_double (isOpen_region F P s), hz]
    rw [show 2*(z.1/2) = z.1 by ring, show 2*(z.2/2) = z.2 by ring]
  have htransport := lintegral_dyadic_mass_transport_halving law hstep hD hequiv
  simp only [logarithmicVolume_restrict_pos] at htransport
  have hright : Measurable fun q : X.states × ℝ => (F.region q.1 s).indicator (fun y => f (q.1,y)) q.2 :=
    hf.indicator (measurableSet_mem_region F s)
  rw [logBand_eq_restrict_logarithmicVolume, Measure.prod_smul_right,
    lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  rw [lintegral_prod _ (measurable_component_average F s hf).aemeasurable,
    lintegral_prod _ hright.aemeasurable]
  refine htransport.trans (lintegral_congr_ae ?_)
  filter_upwards [hb] with P hP
  rw [lintegral_lintegral_swap (f := fun x y => D (P,x,y)) (hD.comp measurable_prodMk_left).aemeasurable]
  apply lintegral_congr
  intro y
  change (∫⁻ x, componentDensity (F.region P s) x y * f (P,y) ∂logarithmicVolume) = _
  simp_rw [componentDensity_symm (F.region P s) _ y]
  have hm : Measurable (componentDensity (F.region P s) y) :=
    (measurable_componentDensity F s).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lintegral_mul_const _ hm, lintegral_componentDensity (isOpen_region F P s) hP]
  by_cases h : y ∈ F.region P s <;> simp [h]

private theorem component_average_lt_half {O : Set ℝ} {w : ℝ → ℝ}
    (hw : Measurable w) (h01 : ∀ y, w y ∈ Icc 0 1)
    (hb : BoundedComponents O) (hs : StrictComponentMeans O w) {x : ℝ} (hx : x ∈ O) :
    (∫⁻ y, componentDensity O x y * ENNReal.ofReal (w y) ∂logarithmicVolume) <
      ENNReal.ofReal (1/2) := by
  obtain ⟨a,b,ha,hab,hc⟩ := hb x hx
  have hm := logmass_component hb hx
  rw [hc] at hm
  let I := Ioo a b
  let L := logarithmicVolume
  have hmpos : 0 < L.real I := ENNReal.toReal_pos hm.1 hm.2
  let : IsFiniteMeasure (L.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hm.2⟩
  have hi : Integrable w (L.restrict I) := Integrable.of_bound hw.aestronglyMeasurable 1
    (.of_forall fun y => by simpa [Real.norm_eq_abs, abs_of_nonneg (h01 y).1] using (h01 y).2)
  have hstrict := hs x hx a b ha hab hc
  rw [← setIntegral_logarithmicVolume_eq_div measurableSet_Ioo (fun y hy => ha.trans hy.1)
    (fun y => w y - 1/2)] at hstrict
  change (∫ y in I, w y - 1/2 ∂L) < 0 at hstrict
  rw [integral_sub hi (integrable_const _), setIntegral_const, smul_eq_mul] at hstrict
  have he (y : ℝ) : componentDensity O x y * ENNReal.ofReal (w y) =
      I.indicator (fun t => (L I)⁻¹ * ENNReal.ofReal (w t)) y := by
    unfold componentDensity
    rw [hc, indicator_mul_left]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hw.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => (h01 y).1)]
  have hrec : (L I)⁻¹ = ENNReal.ofReal (L.real I)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hmpos, Measure.real, ENNReal.ofReal_toReal hm.2]
  rw [hrec, ← ENNReal.ofReal_mul (inv_pos.mpr hmpos).le, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
    inv_mul_eq_div, div_lt_iff₀ hmpos]
  linarith

/-- The invariant band mean is at most one half on every residue satisfying the
component inequalities. Equality forces all positive layers to lie outside the
common-rank region and to have weight one half, for almost every state. -/
theorem stationary_component_mean_bound {X : System} (F : BandFamily X) (s : Phase)
    (hstep : MeasurePreserving X.step (X.invariant : Measure X.states) X.invariant)
    (hcov : ∀ᵐ P ∂(X.invariant : Measure X.states),
      F.region (X.step P) s = (fun z : ℝ => 2*z) ⁻¹' F.region P s)
    (hb : ∀ᵐ P ∂(X.invariant : Measure X.states), BoundedComponents (F.region P s))
    {w : X.states × ℝ → ℝ} (hw : Measurable w) (h01 : ∀ z, w z ∈ Icc 0 1)
    (hwcov : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
      w (X.step P,x) = w (P,2*x))
    (hs : ∀ᵐ P ∂(X.invariant : Measure X.states), StrictComponentMeans (F.region P s) (fun y => w (P,y)))
    (hout : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
      x ∉ F.region P s → w (P,x) ≤ 1/2) :
    let mean := ∫ q, w q ∂(X.invariant : Measure X.states).prod logBand
    mean ≤ 1/2 ∧ (mean = 1/2 →
      ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
        x ∉ F.region P s ∧ w (P,x) = 1/2) := by
  let : IsProbabilityMeasure logBand := logBand_probability
  let law : Measure X.states := X.invariant
  let μ := law.prod logBand
  let V := {q : X.states × ℝ | q.2 ∈ F.region q.1 s}
  let f (q : X.states × ℝ) := ENNReal.ofReal (w q)
  let A (q : X.states × ℝ) := ∫⁻ y, componentDensity (F.region q.1 s) q.2 y * f (q.1,y) ∂logarithmicVolume
  let g := A + Vᶜ.indicator f
  let half := ENNReal.ofReal (1/2)
  have hV : MeasurableSet V := measurableSet_mem_region F s
  have hf : Measurable f := hw.ennreal_ofReal
  have hA : Measurable A := measurable_component_average F s hf
  have hg : Measurable g := hA.add (hf.indicator hV.compl)
  have hfcov : ∀ᵐ P ∂law, ∀ᵐ x ∂logarithmicVolume, f (X.step P,x) = f (P,2*x) := by
    filter_upwards [hwcov] with P hP
    exact ae_logarithmicVolume_iff.mpr (positiveVolume_ac_exp.ae_le
      (hP.mono fun _ hx => congrArg ENNReal.ofReal hx))
  have hreplace : (∫⁻ q, A q ∂μ) = ∫⁻ q, V.indicator f q ∂μ :=
    lintegral_stationary_component_average F s hstep hcov hb hf hfcov
  have htotal : (∫⁻ q, g q ∂μ) = ∫⁻ q, f q ∂μ := by
    change (∫⁻ q, A q + Vᶜ.indicator f q ∂μ) = _
    rw [lintegral_add_left hA, hreplace, ← lintegral_add_left (hf.indicator hV)]
    exact lintegral_congr (congrFun (V.indicator_self_add_compl f))
  have hin : ∀ᵐ q ∂μ, q ∈ V → g q < half := by
    apply (Measure.ae_prod_iff_ae_ae (hV.imp (measurableSet_lt hg measurable_const))).2
    filter_upwards [hb, hs] with P hB hS
    apply ae_of_all
    intro x hx
    have hA' := component_average_lt_half (hw.comp measurable_prodMk_left) (fun y => h01 (P,y)) hB hS hx
    have hxc : (P,x) ∉ Vᶜ := fun h => h hx
    change A (P,x) + Vᶜ.indicator f (P,x) < half
    rw [indicator_of_notMem hxc, add_zero]
    exact hA'
  have hoff (q : X.states × ℝ) (hx : q ∉ V) : g q = f q := by
    have hx' : q.2 ∉ F.region q.1 s := hx
    simp [g, A, f, componentDensity, connectedComponentIn_eq_empty hx', hx]
  have hle : g ≤ᵐ[μ] fun _ => half := by
    have h₀ : ∀ᵐ q ∂μ, q ∉ V → w q ≤ 1/2 :=
      (Measure.ae_prod_iff_ae_ae (hV.compl.imp (measurableSet_le hw measurable_const))).2
        (hout.mono fun _ hP => logBand_ac_exp.ae_le hP)
    filter_upwards [hin,h₀] with q hi ho
    by_cases hx : q ∈ V
    · exact (hi hx).le
    · rw [hoff q hx]
      exact ENNReal.ofReal_le_ofReal (ho hx)
  have hconst : (∫⁻ _ : X.states × ℝ, half ∂μ) = half := by
    simp [μ,law]
  have hbound := (lintegral_mono_ae hle).trans_eq hconst
  have hi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable 1
    (.of_forall fun q => by simpa [Real.norm_eq_abs, abs_of_nonneg (h01 q).1] using (h01 q).2)
  have hmean : ENNReal.ofReal (∫ q, w q ∂μ) = ∫⁻ q, g q ∂μ :=
    (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun q => (h01 q).1)).trans htotal.symm
  refine ⟨(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hmean.le.trans hbound), ?_⟩
  intro he
  have heq : g =ᵐ[μ] fun _ => half := by
    apply ae_eq_of_ae_le_of_lintegral_le hle (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
      measurable_const.aemeasurable
    rw [hconst, ← hmean]
    exact (congrArg ENNReal.ofReal he).symm.le
  have hfull : ∀ᵐ q ∂μ, q ∉ V ∧ w q = 1/2 := by
    filter_upwards [heq, hin] with q hq hi
    have hq' : q ∉ V := fun hx => (hi hx).ne hq
    rw [hoff q hq'] at hq
    exact ⟨hq', (ENNReal.ofReal_eq_ofReal_iff (h01 q).1 (by norm_num)).mp hq⟩
  apply ae_from_logBand hstep (hV.compl.inter (measurableSet_eq_fun hw measurable_const)) _ (Measure.ae_ae_of_ae_prod hfull)
  filter_upwards [hcov, hwcov] with P hr hp
  filter_upwards [hp] with x hx
  change (x ∉ F.region (X.step P) s ∧ w (X.step P,x) = 1/2) ↔ _
  rw [hx,hr]
  rfl

end
end Submission.Obl.E197__dyadic_component_averaging_rigidity
