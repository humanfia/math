import Submission.Lib.RealReflection

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace Submission.Obl.E197__two_varying_layer_ranks_null

/-- A bounded, locally additive increment is linear on a smaller interval.
After subtracting the line through the endpoints of `[0,a]`, doubling modulo
`a` doubles the error. All these errors are bounded on the interval. -/
private theorem linear_of_local_add {k : ℝ → ℝ} {r M : ℝ} (hr : 0 < r)
    (hb : ∀ t, |t| < r → |k t| ≤ M)
    (ha : ∀ s t, |s| < r → |t| < r → |s + t| < r → k (s + t) = k s + k t) :
    ∃ β a : ℝ, 0 < a ∧ ∀ x, |x| ≤ a → k x = β * x := by
  let a := r / 3
  have hapos : 0 < a := by dsimp [a]; positivity
  have hroom : 2 * a < r := by dsimp [a]; linarith
  let β := k a / a
  let d := fun x => k x - β * x
  have hda : d a = 0 := by dsimp [d, β]; field_simp; ring
  have hadd {s t : ℝ} (hs : |s| < r) (ht : |t| < r) (hst : |s + t| < r) :
      d (s + t) = d s + d t := by
    dsimp [d]; rw [ha s t hs ht hst]; ring
  have hstep (x : ℝ) (hx : x ∈ Icc 0 a) : ∃ y ∈ Icc 0 a, d y = 2 * d x := by
    have hx' : |x| < r := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
    have hdbl : |x + x| < r := by rw [abs_of_nonneg (add_nonneg hx.1 hx.1)]; linarith [hx.2]
    have hdx := hadd hx' hx' hdbl
    by_cases h : x+x ≤ a
    · exact ⟨x+x, ⟨add_nonneg hx.1 hx.1, h⟩, by linarith⟩
    · have hy : x+x-a ∈ Icc 0 a := ⟨by linarith, by linarith [hx.2]⟩
      refine ⟨x+x-a, hy, ?_⟩
      have hy' : |x+x-a| < r := by rw [abs_of_nonneg hy.1]; linarith [hy.2]
      have har : |a| < r := by rw [abs_of_pos hapos]; linarith
      have hh := hadd hy' har (by simpa using hdbl)
      rw [sub_add_cancel, hda] at hh
      linarith
  have hzero {x : ℝ} (hx : x ∈ Icc 0 a) : d x = 0 := by
    have iter (n : ℕ) : ∃ y ∈ Icc 0 a, d y = 2^n * d x := by
      induction n with
      | zero => exact ⟨x, hx, by simp⟩
      | succ n ih =>
        obtain ⟨z, hz, he⟩ := ih
        obtain ⟨y, hy, hdy⟩ := hstep z hz
        exact ⟨y, hy, by rw [hdy, he, pow_succ]; ring⟩
    by_contra hn
    have hpos := abs_pos.mpr hn
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((M + |β| * a) / |d x|)
      (by norm_num : (1 : ℝ) < 2)
    obtain ⟨y, hy, hdy⟩ := iter n
    have hbnd : |d y| ≤ M + |β| * a := calc
      _ ≤ |k y| + |β * y| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hy.1]
        exact add_le_add (hb _ (by rw [abs_of_nonneg hy.1]; linarith [hy.2]))
          (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))
    rw [hdy, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)] at hbnd
    exact (not_lt_of_ge hbnd) ((div_lt_iff₀ hpos).mp hn)
  refine ⟨β, a, hapos, fun x hx => sub_eq_zero.mp ?_⟩
  change d x = 0
  by_cases h : 0 ≤ x
  · exact hzero ⟨h, (le_abs_self _).trans hx⟩
  · have hn : -x ∈ Icc 0 a :=
      ⟨by linarith, (neg_le_abs _).trans hx⟩
    have he := hadd (lt_of_le_of_lt hx (by linarith : a < r))
      (s := x) (t := -x) (by rw [abs_neg]; linarith)
      (by simpa using hr)
    rw [add_neg_cancel, hzero ⟨le_rfl, hapos.le⟩, hzero hn] at he
    linarith

/-- Every sufficiently small pair of shifts has a positive common overlap
with a fixed nonnull measurable set of finite measure. -/
private theorem triple_overlap {A : Set ℝ} (hm : MeasurableSet A)
    (hpos : 0 < volume A) (hfin : volume A ≠ ∞) :
    ∃ r : ℝ, 0 < r ∧ ∀ h k : ℝ, |h| < r → |k| < r →
      volume {x ∈ A | x+h ∈ A ∧ x+k ∈ A} ≠ 0 := by
  let shift (h : ℝ) : C(ℝ, ℝ) := ⟨fun x ↦ x+h, by fun_prop⟩
  have hcont : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2 + p.1)
    fun_prop
  have hpres (h : ℝ) : MeasurePreserving (shift h) volume volume :=
    measurePreserving_add_right volume h
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (hcont.tendsto 0)
    (Eventually.of_forall hpres) (hpres 0) hm.nullMeasurableSet hfin
  have hzero : (shift 0) ⁻¹' A = A := by ext x; simp [shift]
  rw [hzero] at ht
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (Iio_mem_nhds (ENNReal.div_pos hpos.ne' (by norm_num : (4 : ℝ≥0∞) ≠ ∞))))
  refine ⟨r, hr, fun h k hh hk he => ?_⟩
  let D (s : ℝ) := ((shift s) ⁻¹' A) ∆ A
  have hD (s : ℝ) (hs : |s| < r) : volume (D s) < volume A / 4 :=
    hd (by simpa [Real.dist_eq] using hs)
  have hincl : A ⊆ {x ∈ A | x+h ∈ A ∧ x+k ∈ A} ∪ D h ∪ D k := by
    intro x hx
    by_cases h1 : x+h ∈ A
    · by_cases h2 : x+k ∈ A
      · exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hx, h2⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨hx, h1⟩))
  have hle := (measure_mono (μ := volume) hincl).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (le_refl (volume (D k)))))
  rw [he, zero_add] at hle
  have hhalf : volume A / 4 + volume A / 4 ≤ volume A := by
    calc
      _ ≤ volume A / 2 + volume A / 2 := by gcongr <;> norm_num
      _ = _ := ENNReal.add_halves _
  exact (not_lt_of_ge hle) ((ENNReal.add_lt_add (hD _ hh) (hD _ hk)).trans_le hhalf)

/-- On a single colour and angle bin, two pairs with the same reflected
coordinate give the same increment for every sufficiently small shift. -/
private theorem linear_increments {A : Set ℝ} (hm : MeasurableSet A) (hpos : 0 < volume A)
    (hfin : volume A ≠ ∞) {f u : ℝ → ℝ} (hb : ∀ x ∈ A, |f x| ≤ 1)
    (hreflect : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, p.1 ∈ A → p.2 ∈ A →
      u (2*p.1-p.2) = 2 * f p.1 - f p.2) :
    ∃ β a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ A → x+t ∈ A → f (x+t) - f x = β*t := by
  obtain ⟨r, hr, hov⟩ := triple_overlap hm hpos hfin
  let inc (t d : ℝ) := ∀ᵐ x ∂(volume : Measure ℝ),
    x ∈ A → x+t ∈ A → f (x+t) - f x = d
  have hex (t : ℝ) : ∃ d : ℝ, |t| < r → inc t d ∧ |d| ≤ 4 := by
    by_cases ht : |t| < r
    · have ht' : |t/2| < r := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hshift := ((measurePreserving_add_right (volume : Measure ℝ) (t/2)).prod
        (measurePreserving_add_right (volume : Measure ℝ) t)).quasiMeasurePreserving.ae hreflect
      have hpairs := Measure.ae_ae_of_ae_prod (hreflect.and hshift)
      obtain ⟨y, ⟨hy, hyt, -⟩, hyRule⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (hov (t/2) (t/2) ht' ht') (ae_restrict_of_ae hpairs)
      refine ⟨2*(f (y+t/2) - f y), fun _ => ⟨?_, ?_⟩⟩
      · filter_upwards [hyRule] with x hx hxA hxt
        have h1 := hx.1 hy hxA
        have h2 := hx.2 hyt hxt
        change u (2*(y+t/2)-(x+t)) = 2*f (y+t/2) - f (x+t) at h2
        rw [show 2*(y+t/2)-(x+t) = 2*y-x by ring] at h2
        linarith
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_sub (f (y+t/2)) (f y), hb _ hy, hb _ hyt]
    · exact ⟨0, fun h => (ht h).elim⟩
  choose k hk using hex
  have hsum (s t : ℝ) (hs : |s| < r) (ht : |t| < r) (hst : |s+t| < r) :
      k (s+t) = k s + k t := by
    have shifted := (measurePreserving_add_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae
      ((hk t ht).1 : inc t (k t))
    obtain ⟨x, ⟨hx, hxs, hxst⟩, h1, h2, h3⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hov s (s+t) hs hst) (ae_restrict_of_ae (((hk s hs).1).and (shifted.and (hk _ hst).1)))
    have hs' := h1 hx hxs
    have ht' := h2 hxs (by simpa [add_assoc] using hxst)
    have hst' := h3 hx hxst
    change f (x+s+t) - f (x+s) = k t at ht'
    rw [add_assoc] at ht'
    linarith
  obtain ⟨β, a, ha, he⟩ := linear_of_local_add hr (fun t h => (hk t h).2) hsum
  refine ⟨β, min a (r/2), lt_min ha (by positivity), fun t ht => ?_⟩
  have htr : |t| < r := lt_of_le_of_lt (ht.trans (min_le_right ..)) (by linarith)
  simpa only [← he t (ht.trans (min_le_left ..))] using (hk t htr).1

/-- Some real interval of any prescribed positive length meets the image of a
nonnull set in positive mass. No regularity of the image law is needed. -/
private theorem exists_bin {A : Set ℝ} (hA : volume A ≠ 0) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ, volume (A ∩ g ⁻¹' Ioo (q : ℝ) ((q : ℝ) + r)) ≠ 0 := by
  by_contra! hbad
  apply hA
  apply measure_mono_null (t := ⋃ q : ℚ, A ∩ g ⁻¹' Ioo (q : ℝ) ((q : ℝ) + r)) ?_
    (measure_iUnion_null hbad)
  intro x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (g x) hr)
  exact mem_iUnion.mpr ⟨q, hx, hq2, by linarith⟩

private theorem affine_on_nonnull_set {A : Set ℝ} {f u : ℝ → ℝ} (hm : MeasurableSet A)
    (hpos : 0 < volume A) (hfin : volume A ≠ ∞) (hf : Measurable f)
    (hb : ∀ x ∈ A, |f x| ≤ 1)
    (hreflect : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, p.1 ∈ A → p.2 ∈ A →
      u (2*p.1-p.2) = 2 * f p.1 - f p.2) :
    ∃ β b : ℝ, volume {x ∈ A | f x = β*x + b} ≠ 0 := by
  obtain ⟨β, a, ha, hinc⟩ := linear_increments hm hpos hfin hb hreflect
  obtain ⟨q, hq⟩ := exists_bin hpos.ne' id ha
  let B := A ∩ Ioo (q : ℝ) ((q : ℝ) + a)
  have hB : volume B ≠ 0 := hq
  let test := fun p : ℝ × ℝ => |p.1| ≤ a → p.2 ∈ A → p.2+p.1 ∈ A →
    f (p.2+p.1) - f p.2 = β*p.1
  have hmeas : MeasurableSet {p | test p} := by
    exact (measurableSet_le measurable_fst.abs measurable_const).imp
      ((hm.preimage measurable_snd).imp ((hm.preimage (measurable_snd.add measurable_fst)).imp
        (measurableSet_eq_fun ((hf.comp (measurable_snd.add measurable_fst)).sub
          (hf.comp measurable_snd)) (measurable_const.mul measurable_fst))))
  have htest : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, test p := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).2
    exact .of_forall fun t => by
      by_cases h : |t| ≤ a
      · exact (hinc t h).mono fun x hx _ => hx
      · exact .of_forall fun _ ht => (h ht).elim
  have hs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae htest)
  obtain ⟨y, hy, hytest⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hB (ae_restrict_of_ae hs)
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-y)).quasiMeasurePreserving.ae hytest
  refine ⟨β, f y-β*y, fun hzero => hB ?_⟩
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [hshift, measure_eq_zero_iff_ae_notMem.mp hzero] with x hx heq hxB
  have hxy : |x+(-y)| ≤ a := abs_le.mpr ⟨by linarith [hxB.2.1, hy.2.2],
    by linarith [hxB.2.2, hy.2.1]⟩
  have h := hx hxy hy.1 (by simpa using hxB.1)
  change f (y+(x+-y)) - f y = β*(x+-y) at h
  rw [show y+(x+-y)=x by ring] at h
  exact heq ⟨hxB.1, by linarith⟩

/-- If the circle-valued cut of the tiles obeys the reflection equation
on same-colour pairs, it is affine in the real layer almost everywhere. -/
theorem exists_affine_cut_of_same_colour_reflection {colour : ℝ → Bool}
    {cut : ℝ → AddCircle (1 : ℝ)} (hc : Measurable colour) (hf : Measurable cut)
    (h : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, 0 < p.1 → 0 < p.2 →
      colour p.1 = colour p.2 → 0 < 2*p.2-p.1 →
        cut (2*p.2-p.1) = cut p.2 + cut p.2 - cut p.1) :
    ∃ β b : ℝ, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      cut x = ((β*x+b : ℝ) : AddCircle (1 : ℝ)) := by
  let I := Ioo (1 : ℝ) (3/2)
  let C (c : Bool) := I ∩ colour ⁻¹' {c}
  have hCm (c : Bool) : MeasurableSet (C c) :=
    measurableSet_Ioo.inter (hc (measurableSet_singleton c))
  obtain ⟨c, hcpos⟩ : ∃ c : Bool, volume (C c) ≠ 0 := by
    by_contra! hz
    have hI : I ⊆ C false ∪ C true := by
      intro x hx
      cases hcx : colour x
      · exact Or.inl ⟨hx, hcx⟩
      · exact Or.inr ⟨hx, hcx⟩
    have := measure_mono_null hI (measure_union_null (hz false) (hz true))
    norm_num [I, Real.volume_Ioo] at this
  let f (x : ℝ) : ℝ := AddCircle.equivIco (1 : ℝ) 0 (cut x)
  have hfm : Measurable f := measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp hf)
  have hcoe (x : ℝ) : ((f x : ℝ) : AddCircle (1 : ℝ)) = cut x := AddCircle.coe_equivIco
  obtain ⟨q, hq⟩ := exists_bin hcpos f (by norm_num : (0 : ℝ) < 1/16)
  let A := C c ∩ f ⁻¹' Ioo (q : ℝ) ((q : ℝ)+1/16)
  have hAm : MeasurableSet A := (hCm c).inter (hfm measurableSet_Ioo)
  have hAI : A ⊆ I := fun _ h => h.1.1
  have hAfin : volume A ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [I, Real.volume_Ioo]) (measure_mono hAI)
  let u (t : ℝ) : ℝ := AddCircle.equivIco (1 : ℝ) ((q : ℝ)-1/4) (cut t)
  have hAref : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, p.1 ∈ A → p.2 ∈ A →
      u (2*p.1-p.2) = 2*f p.1 - f p.2 := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h] with p hp hy hz
    have hposy : 1 < p.1 := (hAI hy).1
    have hposz : 1 < p.2 := (hAI hz).1
    have hbound : p.2 < 3/2 := (hAI hz).2
    have hcy : colour p.1 = c := hy.1.2
    have hcz : colour p.2 = c := hz.1.2
    have he := hp (by linarith : 0 < p.2)
      (by linarith : 0 < p.1) (hcz.trans hcy.symm)
      (by linarith : 0 < 2*p.1-p.2)
    change cut (2*p.1-p.2) = cut p.1 + cut p.1 - cut p.2 at he
    have hval : cut (2*p.1-p.2) = ((2*f p.1 - f p.2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [he, two_mul (f p.1), AddCircle.coe_sub, AddCircle.coe_add, hcoe, hcoe]
    have hby : f p.1 ∈ Ioo (q : ℝ) ((q : ℝ)+1/16) := hy.2
    have hbz : f p.2 ∈ Ioo (q : ℝ) ((q : ℝ)+1/16) := hz.2
    dsimp only [u]
    rw [hval]
    exact AddCircle.equivIco_coe_of_mem ⟨by linarith [hby.1, hbz.2],
      by linarith [hby.2, hbz.1]⟩
  obtain ⟨β, b, hab⟩ := affine_on_nonnull_set hAm (pos_iff_ne_zero.mpr hq) hAfin hfm
    (fun x _ => by
      have hx := (AddCircle.equivIco (1 : ℝ) 0 (cut x)).2
      change 0 ≤ f x ∧ f x < 0+1 at hx
      rw [abs_of_nonneg hx.1]
      linarith [hx.2]) hAref
  let S := Ioi (0 : ℝ) ∩ {x : ℝ | cut x = ((β*x+b : ℝ) : AddCircle (1 : ℝ))}
  have hSm : MeasurableSet S :=
    measurableSet_Ioi.inter (measurableSet_eq_fun hf (g := fun x : ℝ ↦
      ((β*x+b : ℝ) : AddCircle (1 : ℝ))) (by fun_prop))
  have hSpos : volume S ≠ 0 := by
    refine fun hz => hab (measure_mono_null ?_ hz)
    intro x hx
    have hxI : 1 < x := (hAI hx.1).1
    exact ⟨zero_lt_one.trans hxI, (hcoe x).symm.trans (congrArg (fun z : ℝ ↦ (z : AddCircle (1 : ℝ))) hx.2)⟩
  refine ⟨β, b, ?_⟩
  have hfull := Submission.Lib.RealReflection.ae_mem_of_ae_same_class_reflection
    hSm (fun _ h => h.1) hSpos hc (by
      filter_upwards [h] with p hp hx hy hc' hz
      refine ⟨hz, (hp hx.1 hy.1 hc' hz).trans ?_⟩
      rw [hx.2, hy.2, ← AddCircle.coe_add, ← AddCircle.coe_sub]
      congr 1
      ring)
  exact hfull.mono fun _ hx => hx.2

end Submission.Obl.E197__two_varying_layer_ranks_null
