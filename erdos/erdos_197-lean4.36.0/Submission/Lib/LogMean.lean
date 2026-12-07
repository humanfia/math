-- Adapted from: here:root
import Submission.Lib.LogMean.Density

/-!
Logarithmic mean comparison on a positive interval, from section 10 of the supplied proof.
We integrate the reflection inequality against a positive density for the two inverse branches
of interval doubling. Equality forces anti-invariance under doubling, and ergodicity of
quadrupling on the additive circle forces the function to vanish.
-/

open MeasureTheory Set Filter

namespace Submission.Lib.LogMean

noncomputable section

private def unitDouble (t : ℝ) := if t ≤ 1/2 then 2*t else 2*t-1

private abbrev unitBand := Ioc (0:ℝ) 1

private abbrev unitVolume := (volume : Measure ℝ).restrict unitBand

private theorem measurable_unitDouble : Measurable unitDouble :=
  Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

private theorem unitDouble_mem {t : ℝ} (ht : t ∈ unitBand) : unitDouble t ∈ unitBand := by
  obtain ⟨ht0, ht1⟩ := ht
  unfold unitDouble
  split <;> constructor <;> linarith

private theorem affine_qmp (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    QuasiMeasurePreserving (fun t : ℝ => a + b*t) volume volume :=
  (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving.comp
    ((volume : Measure ℝ).quasiMeasurePreserving_smul hb)

private theorem ae_unitDouble {P : ℝ → Prop} (h : ∀ᵐ t ∂unitVolume, P t) :
    ∀ᵐ t ∂unitVolume, P (unitDouble t) := by
  have h' := (ae_restrict_iff' measurableSet_Ioc).mp h
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [(affine_qmp 0 (by norm_num : (2:ℝ) ≠ 0)).ae h',
    (affine_qmp (-1) (by norm_num : (2:ℝ) ≠ 0)).ae h'] with t h₁ h₂ ht
  have hm := unitDouble_mem ht
  simp only [zero_add] at h₁
  rw [show -1+2*t = 2*t-1 by ring] at h₂
  unfold unitDouble at hm ⊢
  split_ifs at hm ⊢ with hc
  · exact h₁ hm
  · exact h₂ hm

private theorem ae_zero_of_unitDouble {f : ℝ → ℝ} (hf : Measurable f)
    (hflip : ∀ᵐ t ∂unitVolume, f (unitDouble t) = -f t) : f =ᵐ[unitVolume] 0 := by
  let C := AddCircle (1:ℝ)
  let π : ℝ → C := (↑)
  let g := AddCircle.liftIoc (1:ℝ) 0 f
  have hm : Measurable g := hf.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1:ℝ) 0).measurable)
  have hπ : MeasurePreserving π unitVolume volume := by
    simpa only [zero_add] using AddCircle.measurePreserving_mk (1:ℝ) 0
  have hg {t : ℝ} (ht : t ∈ unitBand) : g (π t) = f t :=
    AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using ht)
  have hπD (t : ℝ) : π (unitDouble t) = (2:ℕ) • π t := by
    unfold unitDouble π
    split <;> simp only [two_mul, AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_period,
      sub_zero, two_nsmul]
  have hc : ∀ᵐ z : C ∂volume, g ((2:ℕ) • z) = -g z := by
    rw [← hπ.map_eq, ae_map_iff hπ.measurable.aemeasurable]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hflip] with t ht h
      rw [← hπD, hg (unitDouble_mem ht), hg ht, h]
    · exact measurableSet_eq_fun (hm.comp (by fun_prop)) hm.neg
  have h₂ := AddCircle.ergodic_nsmul (T := (1:ℝ)) (n := 2) (by norm_num)
  have h₄ := AddCircle.ergodic_nsmul (T := (1:ℝ)) (n := 4) (by norm_num)
  have hsame : (g ∘ (fun z : C => (4:ℕ) • z)) =ᵐ[volume] g := by
    filter_upwards [hc, h₂.toMeasurePreserving.quasiMeasurePreserving.ae hc] with z h h'
    change g ((4:ℕ) • z) = g z
    change g ((2:ℕ) • ((2:ℕ) • z)) = -g ((2:ℕ) • z) at h'
    simpa only [← mul_smul, show (2:ℕ)*2 = 4 by decide, h, neg_neg] using h'
  obtain ⟨v, hv⟩ := h₄.ae_eq_const_of_ae_eq_comp₀ hm.nullMeasurable hsame
  have hv0 : v = 0 := by
    obtain ⟨z, hz, hz', hzD⟩ := (hv.and (hc.and (h₂.toMeasurePreserving.quasiMeasurePreserving.ae hv))).exists
    change g z = v at hz
    change g ((2:ℕ) • z) = v at hzD
    linarith
  filter_upwards [hπ.quasiMeasurePreserving.ae hv, ae_restrict_mem measurableSet_Ioc] with t ht hmem
  exact (hg hmem).symm.trans (ht.trans hv0)

private theorem integrableOn_unit_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {bound : ℝ}
    (hbound : ∀ᵐ t ∂unitVolume, |f t| ≤ bound) : Integrable f unitVolume :=
  memLp_one_iff_integrable.mp (MemLp.of_bound hf.aestronglyMeasurable bound hbound)

private theorem transfer_integral {f k : ℝ → ℝ} (hf : Measurable f) (hk : Measurable k)
    (hbound : ∀ᵐ t ∂unitVolume, |f t| ≤ 1) {B : ℝ}
    (hkB : ∀ t ∈ Icc 0 1, |k t| ≤ B) :
    (∫ t, k t * f (unitDouble t) ∂unitVolume) =
      ∫ t, (k (t/2) + k ((t+1)/2))/2 * f t ∂unitVolume := by
  let g (t : ℝ) := k t * f (unitDouble t)
  have hgm : Measurable g := hk.mul (hf.comp measurable_unitDouble)
  have hgI : IntegrableOn g unitBand := by
    apply integrableOn_unit_of_bdd hgm
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_unitDouble hbound] with t ht htD
    change |k t * f (unitDouble t)| ≤ B
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul (hkB t ⟨ht.1.le, ht.2⟩) htD (abs_nonneg _) ((abs_nonneg _).trans (hkB t ⟨ht.1.le, ht.2⟩))
  let L (t : ℝ) := k (t/2) * f t
  let R (t : ℝ) := k ((t+1)/2) * f t
  have hint {v : ℝ → ℝ} (hm : Measurable v) (hv : MapsTo v unitBand (Icc 0 1)) :
      Integrable (fun t => k (v t) * f t) unitVolume :=
    (integrableOn_unit_of_bdd hf hbound).bdd_mul (hk.comp hm).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => hkB _ (hv ht))
  have hL : Integrable L unitVolume := hint (by fun_prop) (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hR : Integrable R unitVolume := hint (by fun_prop) (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
  have adj : (∫ t in (0:ℝ)..1/2, g t) + (∫ t in (1/2:ℝ)..1, g t) = ∫ t in (0:ℝ)..1, g t := by
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hgI.mono_set (Ioc_subset_Ioc_right (by norm_num)))
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hgI.mono_set (Ioc_subset_Ioc_left (by norm_num)))
  have left : (∫ t, L t ∂unitVolume) = 2 * ∫ t in (0:ℝ)..1/2, g t := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    calc
      ∫ t in (0:ℝ)..1, L t = ∫ t in (0:ℝ)..1, g (0 + (1/2)*t) := by
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall fun t ht => ?_
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
        have hel : t/2 ≤ 1/2 := by linarith [ht.2]
        rw [show 0+(1/2)*t = t/2 by ring]
        simp only [g, L, unitDouble, hel, ↓reduceIte, show 2*(t/2)=t by ring]
      _ = _ := by rw [intervalIntegral.integral_comp_add_mul _ (by norm_num)]; norm_num
  have right : (∫ t, R t ∂unitVolume) = 2 * ∫ t in (1/2:ℝ)..1, g t := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    calc
      ∫ t in (0:ℝ)..1, R t = ∫ t in (0:ℝ)..1, g (1/2 + (1/2)*t) := by
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall fun t ht => ?_
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
        have he : ¬ (t+1)/2 ≤ 1/2 := by linarith [ht.1]
        rw [show 1/2 + (1/2)*t = (t+1)/2 by ring]
        simp only [g, R, unitDouble, he, ↓reduceIte, show 2*((t+1)/2)-1=t by ring]
      _ = _ := by rw [intervalIntegral.integral_comp_add_mul _ (by norm_num)]; norm_num
  have hfunction (t : ℝ) : (k (t/2) + k ((t+1)/2))/2 * f t = (1/2) * (L t + R t) := by
    unfold L R
    ring
  rw [show (∫ t, k t*f (unitDouble t) ∂unitVolume) = ∫ t in (0:ℝ)..1, g t from
    (intervalIntegral.integral_of_le (by norm_num)).symm]
  simp_rw [hfunction]
  rw [integral_const_mul, integral_add hL hR, left, right]
  linarith

private theorem unit_log_mean {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ᵐ t ∂unitVolume, |f t| ≤ 1)
    (hd : ∀ᵐ t ∂unitVolume, f t + f (unitDouble t) ≤ 0) {A : ℝ} (hA : 0 < A) :
    (∫ t, f t / (A+t) ∂unitVolume) ≤ 0 ∧
    ((∫ t, f t / (A+t) ∂unitVolume) = 0 → f =ᵐ[unitVolume] 0) := by
  obtain ⟨k, hm, hk⟩ := exists_log_transfer_density hA
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) : |k t| ≤ A⁻¹ := by
    rw [abs_of_pos (hk t ht).1]
    exact (hk t ht).2.1
  have hioc : ∀ᵐ t ∂unitVolume, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le, h.2⟩
  have hbk : ∀ᵐ t ∂unitVolume, |k t| ≤ A⁻¹ := hioc.mono fun t ht => hbound t ht
  let kt (t : ℝ) := (k (t/2) + k ((t+1)/2))/2
  have hkm : Measurable kt := by unfold kt; fun_prop
  have hkT : ∀ᵐ t ∂unitVolume, |kt t| ≤ A⁻¹ := by
    filter_upwards [hioc] with t ht
    obtain ⟨tlo, thi⟩ := ht
    have h₁ := abs_le.mp (hbound (t/2) ⟨by linarith, by linarith⟩)
    have h₂ := abs_le.mp (hbound ((t+1)/2) ⟨by linarith, by linarith⟩)
    unfold kt
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.1], by linarith [h₁.2,h₂.2]⟩
  have hInt := integrableOn_unit_of_bdd hf hb
  have hDInt := integrableOn_unit_of_bdd (hf.comp measurable_unitDouble) (ae_unitDouble hb)
  have h₁ := hInt.bdd_mul hm.aestronglyMeasurable hbk
  have h₂ := hDInt.bdd_mul hm.aestronglyMeasurable hbk
  change Integrable (fun x => k x * f (unitDouble x)) unitVolume at h₂
  have h₃ := hInt.bdd_mul hkm.aestronglyMeasurable hkT
  let g (t : ℝ) := k t * (f t + f (unitDouble t))
  have hgi : Integrable g unitVolume := by simpa only [g, mul_add, Pi.add_def] using h₁.add h₂
  have heq : (∫ t, f t / (A+t) ∂unitVolume) = ∫ t, g t ∂unitVolume := by
    calc
      _ = ∫ t, k t * f t + kt t * f t ∂unitVolume := by
        apply integral_congr_ae
        filter_upwards [hioc] with t ht
        rw [div_eq_mul_inv, ← (hk t ht).2.2]
        unfold kt
        ring
      _ = _ := by
        simp only [g, mul_add, integral_add h₁ h₃, integral_add h₁ h₂,
          transfer_integral hf hm hb hbound, kt]
  rw [heq]
  have hgn : ∀ᵐ t ∂unitVolume, g t ≤ 0 := by
    filter_upwards [hd, hioc] with t h ht
    exact mul_nonpos_of_nonneg_of_nonpos (hk t ht).1.le h
  refine ⟨integral_nonpos_of_ae hgn, fun hz => ?_⟩
  have h0 : g =ᵐ[unitVolume] 0 :=
    (integral_eq_iff_of_ae_le hgi (integrable_zero _ _ _) hgn).mp (by simpa using hz)
  apply ae_zero_of_unitDouble hf
  filter_upwards [h0, hioc] with t h ht
  have hsum : f t + f (unitDouble t) = 0 := (mul_eq_zero.mp h).resolve_left (hk t ht).1.ne'
  linarith

/-- Doubling in the interval with endpoints `left` and `right`, wrapping at its midpoint. -/
def intervalDouble (left right x : ℝ) := if 2*x < left+right then 2*x-left else 2*x-right

/-- The strict logarithmic mean inequality for the two comparisons obtained by reflecting at
both boundaries of a bounded positive rank interval. -/
theorem integral_div_nonpos_of_ae_add_comp_intervalDouble_nonpos
    {left right : ℝ} (hleft : 0 < left) (hinterval : left < right) {weight : ℝ → ℝ}
    (hweight : Measurable weight)
    (hbounded : ∀ᵐ x ∂volume.restrict (Ioo left right), |weight x| ≤ 1)
    (hreflection : ∀ᵐ x ∂volume.restrict (Ioo left right),
      weight x + weight (intervalDouble left right x) ≤ 0) :
    (∫ x in Ioo left right, weight x / x) ≤ 0 ∧
    ((∫ x in Ioo left right, weight x / x) = 0 → weight =ᵐ[volume.restrict (Ioo left right)] 0) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hbounded hreflection ⊢
  let h := right-left
  have hpos : 0 < h := sub_pos.mpr hinterval
  let view (t : ℝ) := left + h*t
  let f (t : ℝ) := weight (view t)
  have hf : Measurable f := hweight.comp (by unfold view; fun_prop)
  have hmem (t : ℝ) (ht : t ∈ unitBand) : view t ∈ Ioc left right := by
    constructor
    · dsimp [view]; linarith [mul_pos hpos ht.1]
    · have := mul_le_mul_of_nonneg_left ht.2 hpos.le
      dsimp only [view, h] at *
      linarith
  have pull {P : ℝ → Prop} (hp : ∀ᵐ x ∂volume.restrict (Ioc left right), P x) :
      ∀ᵐ t ∂unitVolume, P (view t) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ((affine_qmp left hpos.ne').ae ((ae_restrict_iff' measurableSet_Ioc).mp hp)).mono
      fun t h ht => h (hmem t ht)
  have hb : ∀ᵐ t ∂unitVolume, |f t| ≤ 1 := pull hbounded
  have hd : ∀ᵐ t ∂unitVolume, f t + f (unitDouble t) ≤ 0 := by
    filter_upwards [pull hreflection, ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1/2))] with t ht hne
    have heq : view (unitDouble t) = intervalDouble left right (view t) := by
      have he : right = left+h := by dsimp [h]; ring
      unfold view unitDouble intervalDouble
      rw [he]
      rcases hne.lt_or_gt with hlt | hgt
      · have ha : 2*(left+h*t) < left+(left+h) := by nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
        simp only [hlt.le, ha, ↓reduceIte]
        ring
      · have ha : ¬ 2*(left+h*t) < left+(left+h) := by nlinarith [mul_pos hpos (sub_pos.mpr hgt)]
        simp only [not_le.mpr hgt, ha, ↓reduceIte]
        ring
    simpa only [f, heq] using ht
  have hA : 0 < left/h := div_pos hleft hpos
  obtain ⟨hn, hz⟩ := unit_log_mean hf hb hd hA
  have he : (∫ t, f t / (left/h+t) ∂unitVolume) = ∫ x in Ioc left right, weight x / x := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le hinterval.le]
    have ht (t : ℝ) : f t / (left/h+t) = h * ((weight (view t)) / (view t)) := by
      change weight (view t) / (left/h+t) = _
      rw [show left/h+t = view t / h by dsimp [view]; field_simp]
      rw [div_div_eq_mul_div]
      ring
    simp_rw [ht]
    rw [intervalIntegral.integral_const_mul]
    have hc := intervalIntegral.integral_comp_add_mul (a := (0:ℝ)) (b := 1)
      (fun x => weight x / x) hpos.ne' left
    change (∫ t in (0:ℝ)..1, weight (view t) / view t) = _ at hc
    rw [hc]
    simp [h, sub_ne_zero.mpr hinterval.ne', smul_eq_mul]
  rw [← he]
  refine ⟨hn, fun hzero => ?_⟩
  have hn := (ae_restrict_iff' measurableSet_Ioc).mp (hz hzero)
  have ht := (affine_qmp (-left/h) (inv_ne_zero hpos.ne')).ae hn
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [ht] with x hx hxI
  have hback : -left/h+h⁻¹*x = (x-left)/h := by ring
  rw [hback] at hx
  have hm : (x-left)/h ∈ unitBand := ⟨div_pos (sub_pos.mpr hxI.1) hpos,
    (div_le_one hpos).mpr (sub_le_sub_right hxI.2 _)⟩
  have hf0 := hx hm
  simpa [f, view, hpos.ne', mul_div_cancel₀, mul_comm h] using hf0

end
end Submission.Lib.LogMean
