-- Adapted from: here:o009
import Submission.Lib.RealReflection

namespace Submission.Lib.SectionRankStability

open Filter MeasureTheory Set
open scoped ENNReal

/-- On an unwrapped angular line, a nonnull rank level that contains its almost
every reflected pair is conull. -/
theorem ae_mem_reflection_closed_level {A : Set ℝ} (hA : MeasurableSet A) (hpos : volume A ≠ 0)
    (href : ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ A → z.2 ∈ A → 2*z.2-z.1 ∈ A) : ∀ᵐ x ∂volume, x ∈ A := by
  let tail (n : ℕ) := A ∩ Ioi (-(n : ℝ))
  obtain ⟨n₀, hn₀⟩ : ∃ n, volume (tail n) ≠ 0 := by
    by_contra! h
    apply hpos
    refine measure_mono_null ?_ (measure_iUnion_null h)
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion.mpr ⟨n, hx, by change -(n : ℝ) < x; linarith⟩
  have full (n : ℕ) (hn : n₀ ≤ n) : ∀ᵐ x ∂(volume : Measure ℝ), -(n : ℝ) < x → x ∈ A := by
    let shift (x : ℝ) := -(n : ℝ) + x
    let T := shift ⁻¹' tail n
    have hshift : MeasurePreserving shift volume volume := measurePreserving_add_left _ _
    have hm : MeasurableSet (tail n) := hA.inter measurableSet_Ioi
    have hT : MeasurableSet T := hshift.measurable hm
    have hs : 0 < volume T := by
      rw [show volume T = volume (tail n) from hshift.measure_preimage hm.nullMeasurableSet]
      apply (pos_iff_ne_zero.mpr hn₀).trans_le
      exact measure_mono (inter_subset_inter_right _ (Ioi_subset_Ioi (neg_le_neg (by exact_mod_cast hn))))
    have hbound : T ⊆ Ioi 0 := by
      intro x hx
      have h : -(n : ℝ) < -(n : ℝ) + x := hx.2
      exact pos_of_lt_add_right h
    have hp : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi 0), x ∈ T := by
      apply Submission.Lib.RealReflection.ae_mem_of_ae_same_class_reflection
        (colour := fun _ ↦ false) hT hbound hs.ne' measurable_const
      filter_upwards [(hshift.quasiMeasurePreserving.prodMap hshift.quasiMeasurePreserving).ae href] with z hz h₁ h₂ _ hpos'
      refine ⟨?_, ?_⟩
      · change -(n : ℝ) + (2*z.2-z.1) ∈ A
        convert hz h₁.1 h₂.1 using 1
        change -(n : ℝ) + (2*z.2-z.1) = 2*(-(n : ℝ)+z.2)-(-(n : ℝ)+z.1)
        ring
      · change -(n : ℝ) < -(n : ℝ)+(2*z.2-z.1)
        linarith
    have hback := (measurePreserving_add_left (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioi).mp hp)
    filter_upwards [hback] with x hx hbound
    have hh := hx (show 0 < (n : ℝ)+x by linarith)
    have hh' : -(n : ℝ)+((n : ℝ)+x) ∈ A := hh.1
    simpa only [neg_add_cancel_left] using hh'
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (full n)] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (-x)
  apply hx (max n₀ n) (le_max_left ..)
  have hn' : (n : ℝ) ≤ (max n₀ n : ℕ) := by exact_mod_cast le_max_right n₀ n
  linarith

/-- Countable support of the stable colour and rank on a line, together with the
adjacent-tie rule on that line, pins down the colour and rank almost everywhere. -/
theorem ae_constant_of_countable_reflected_levels {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → α} (hf : Measurable f) {D : Set α}
    (hD : D.Countable) (hcover : ∀ᵐ x ∂volume, f x ∈ D)
    (hreflect : ∀ᵐ z ∂(volume : Measure ℝ).prod volume, f z.1 = f z.2 →
      f (2*z.2-z.1) = f z.1) :
    ∃ a ∈ D, ∀ᵐ x ∂volume, f x = a := by
  obtain ⟨a, ha, hpos⟩ : ∃ a ∈ D, volume (f ⁻¹' {a}) ≠ 0 := by
    by_contra! hall
    have hz := ae_ball_iff hD |>.mpr fun a ha ↦ measure_eq_zero_iff_ae_notMem.mp (hall a ha)
    obtain ⟨x, hx, hnone⟩ := (hcover.and hz).exists
    exact hnone (f x) hx rfl
  refine ⟨a, ha, ae_mem_reflection_closed_level (hf (measurableSet_singleton a)) hpos ?_⟩
  filter_upwards [hreflect] with z hz hx hy
  exact (hz (hx.trans hy.symm)).trans hx

end Submission.Lib.SectionRankStability
