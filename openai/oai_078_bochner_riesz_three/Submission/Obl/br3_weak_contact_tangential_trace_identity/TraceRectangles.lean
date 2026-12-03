import Submission.Obl.br3_weak_contact_tangential_trace_identity.Trace
import Submission.Obl.br3_weak_contact_tangential_trace_identity.Coordinates

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set MeasureTheory
open scoped Topology Pointwise ENNReal

/-- Bounded measurable fields have integrable errors on finite rectangles. -/
lemma integrableOn_rect_error {g : (ℝ × ℝ) → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ q, |g q| ≤ M) (x : ℝ × ℝ) (p G a b c d : ℝ) (k : Fin 2) :
    IntegrableOn (fun q => |g (x + tangentCoordinates p k q) - G|)
      (Ioc a b ×ˢ Ioc c d) := by
  apply IntegrableOn.of_bound
    ((measure_mono (s := Ioc a b ×ˢ Ioc c d) (t := Icc a b ×ˢ Icc c d)
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
    (((hg.comp (measurable_const.add (tangentCoordinates p k).continuous.measurable)).sub_const G).abs.aestronglyMeasurable)
    (M + |G|)
  filter_upwards with q
  simpa only [Real.norm_eq_abs, abs_abs, Function.comp_apply, Pi.add_apply] using
    (abs_sub (g (x + tangentCoordinates p k q)) G).trans (add_le_add (hM _) le_rfl)

lemma rect_error_intervalIntegrable {g : (ℝ × ℝ) → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ q, |g q| ≤ M) (i u p G : ℝ) (k : Fin 2)
    {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b) :
    IntervalIntegrable (fun s => ∫ t in a..b,
      |g (i + sideSign k * s - p * t, u + t) - G|) volume 0 r := by
  have hfi := integrableOn_rect_error hg hM (i, u) p G 0 r a b k
  have hprod : Integrable (fun q => |g ((i, u) + tangentCoordinates p k q) - G|)
      ((volume.restrict (Ioc (0 : ℝ) r)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact hfi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  simpa only [IntegrableOn, intervalIntegral.integral_of_le hab, tangentCoordinates_apply,
    Prod.mk_add_mk, add_sub_assoc] using hprod.integral_prod_left

/-- A tangent half-ball trace controls every fixed rectangle on that side. -/
theorem HasSideTrace.on_tangent_rectangle {g : (ℝ × ℝ) → ℝ}
    {x : ℝ × ℝ} {p G : ℝ} {k : Fin 2} (htr : HasSideTrace g x p G k)
    (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun h : ℝ => ∫ q in Ioc (0 : ℝ) α ×ˢ Ioc (-1 : ℝ) 1,
      |g (x + h • tangentCoordinates p k q) - G|) (𝓝[>] 0) (𝓝 0) := by
  let E := tangentCoordinates p k '' (Ioc (0 : ℝ) α ×ˢ Ioc (-1 : ℝ) 1)
  have hgeom : ∀ q ∈ E, ‖q‖ < α + |p| + 2 ∧
      (if k = 0 then q.1 + p * q.2 < 0 else 0 < q.1 + p * q.2) := by
    rintro q ⟨z, hz, rfl⟩
    have hs : |z.1| ≤ α := by rw [abs_of_pos hz.1.1]; exact hz.1.2
    have ht : |z.2| ≤ 1 := abs_le.mpr ⟨hz.2.1.le, hz.2.2⟩
    have hx : |sideSign k * z.1 - p * z.2| ≤ α + |p| := by
      calc
        _ ≤ |sideSign k * z.1| + |p * z.2| := abs_sub _ _
        _ = |z.1| + |p| * |z.2| := by rw [abs_mul, abs_mul, abs_sideSign, one_mul]
        _ ≤ α + |p| := by nlinarith [abs_nonneg p]
    constructor
    · simp only [tangentCoordinates_apply, Prod.norm_def, Real.norm_eq_abs]
      exact max_lt (by linarith) (by linarith [abs_nonneg p])
    · simp only [tangentCoordinates_apply]
      have he : sideSign k * z.1 - p * z.2 + p * z.2 = sideSign k * z.1 := by ring
      rw [he]
      unfold sideSign
      split_ifs <;> simp_all
  have ht := htr.on_bounded_domain hg hM (by positivity : 0 < α + |p| + 2) hgeom
  convert ht using 1
  ext h
  exact ((tangentCoordinates_measurePreserving p k).setIntegral_image_emb
    (tangentCoordinates p k).toHomeomorph.measurableEmbedding
    (fun q => |g (x + h • q) - G|) _).symm

lemma smul_tangent_rectangle {α h : ℝ} (hh : 0 < h) :
    h • (Ioc (0 : ℝ) α ×ˢ Ioc (-1 : ℝ) 1) =
      Ioc (0 : ℝ) (α * h) ×ˢ Ioc (-h) h := by
  rw [smul_set_prod, LinearOrderedField.smul_Ioc hh, LinearOrderedField.smul_Ioc hh]
  simp only [mul_zero, mul_one, mul_neg_one, mul_comm h α]

/-- Express the physical double error integral using fixed rescaled coordinates. -/
theorem rect_error_rescaling {g : (ℝ × ℝ) → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ q, |g q| ≤ M) (i u p G : ℝ) (k : Fin 2)
    {α h : ℝ} (hα : 0 < α) (hh : 0 < h) :
    (∫ s in (0 : ℝ)..α * h, ∫ t in (-h)..h,
      |g (i + sideSign k * s - p * t, u + t) - G|) =
      h ^ 2 * ∫ q in Ioc (0 : ℝ) α ×ˢ Ioc (-1 : ℝ) 1,
        |g ((i, u) + h • tangentCoordinates p k q) - G| := by
  let f := fun q : ℝ × ℝ => |g ((i, u) + tangentCoordinates p k q) - G|
  have hfi := integrableOn_rect_error hg hM (i, u) p G 0 (α * h) (-h) h k
  have hfub := setIntegral_prod f (by
    simpa only [Measure.volume_eq_prod] using hfi)
  rw [← Measure.volume_eq_prod] at hfub
  have hs := Measure.setIntegral_comp_smul_of_pos volume f
    (Ioc (0 : ℝ) α ×ˢ Ioc (-1 : ℝ) 1) hh
  rw [smul_tangent_rectangle hh] at hs
  simp only [Module.finrank_prod, Module.finrank_self, show 1 + 1 = 2 from rfl,
    smul_eq_mul] at hs
  have heq : (fun q : ℝ × ℝ => f (h • q)) =
      (fun q => |g ((i, u) + h • tangentCoordinates p k q) - G|) := by
    funext q
    dsimp only [f]
    rw [map_smul]
  rw [heq] at hs
  have hd : (∫ s in (0 : ℝ)..α * h, ∫ t in (-h)..h,
      |g (i + sideSign k * s - p * t, u + t) - G|) =
      ∫ q in Ioc (0 : ℝ) (α * h) ×ˢ Ioc (-h) h, f q := by
    rw [intervalIntegral.integral_of_le (le_of_lt (mul_pos hα hh))]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
    rw [hfub]
    simp only [f, tangentCoordinates_apply, Prod.mk_add_mk, add_sub_assoc]
  rw [hd, hs]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh.ne'), one_mul]

/-- Strong half-ball traces imply normalized strong traces on thin tangent rectangles. -/
theorem rect_error_tendsto {g : (ℝ × ℝ) → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ q, |g q| ≤ M) {i u p G : ℝ} {k : Fin 2}
    (htr : HasSideTrace g (i, u) p G k) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun h : ℝ => (∫ s in (0 : ℝ)..α * h, ∫ t in (-h)..h,
      |g (i + sideSign k * s - p * t, u + t) - G|) / (2 * h * (α * h)))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (htr.on_tangent_rectangle hg hM hα).div_const (2 * α)
  simp only [zero_div] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [rect_error_rescaling hg hM i u p G k hα hh]
  field_simp

end Submission.Obl.br3_weak_contact_tangential_trace_identity
