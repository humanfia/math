import Mathlib

namespace Submission.Lib.KirbyIsotopy

open Set Filter
open scoped Topology

/-- Piecewise linear weight with value one at the middle point and zero outside
the interval. The outer truncations give bounds even for degenerate intervals. -/
private noncomputable def hat (l u c x : ℝ) :=
  max 0 (min 1 (min ((x-l)/(c-l)) ((u-x)/(u-c))))

noncomputable def stretch (l u c d x : ℝ) := x + (d-c) * hat l u c x

private theorem hat_mem (l u c x : ℝ) : hat l u c x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem stretch_same (l u c x : ℝ) : stretch l u c c x = x := by simp [stretch]

theorem stretch_below {l u c d x : ℝ} (hl : l < c) (hx : x ≤ l) :
    stretch l u c d x = x := by
  have h : (x-l)/(c-l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hl.le)
  have hz : hat l u c x = 0 := max_eq_left ((min_le_right ..).trans ((min_le_left ..).trans h))
  simp [stretch, hz]

theorem stretch_above {l u c d x : ℝ} (hu : c < u) (hx : u ≤ x) :
    stretch l u c d x = x := by
  have h : (u-x)/(u-c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hu.le)
  have hz : hat l u c x = 0 := max_eq_left ((min_le_right ..).trans ((min_le_right ..).trans h))
  simp [stretch, hz]

private theorem stretch_left {l u c d x : ℝ} (hl : l < c) (hu : c < u) (hx : x ∈ Icc l c) :
    stretch l u c d x = l + (x-l)/(c-l)*(d-l) := by
  have hl' := sub_pos.mpr hl
  have hu' := sub_pos.mpr hu
  have h0 := div_nonneg (sub_nonneg.mpr hx.1) hl'.le
  have h1 : (x-l)/(c-l) ≤ 1 := (div_le_one hl').mpr (by linarith [hx.2])
  have h2 : 1 ≤ (u-x)/(u-c) := (one_le_div hu').mpr (by linarith [hx.2])
  rw [stretch, hat, min_eq_left (h1.trans h2), min_eq_right h1, max_eq_right h0]
  field_simp
  ring

private theorem stretch_right {l u c d x : ℝ} (hl : l < c) (hu : c < u) (hx : x ∈ Icc c u) :
    stretch l u c d x = u - (u-x)/(u-c)*(u-d) := by
  have hl' := sub_pos.mpr hl
  have hu' := sub_pos.mpr hu
  have h0 := div_nonneg (sub_nonneg.mpr hx.2) hu'.le
  have h1 : (u-x)/(u-c) ≤ 1 := (div_le_one hu').mpr (by linarith [hx.1])
  have h2 : 1 ≤ (x-l)/(c-l) := (one_le_div hl').mpr (by linarith [hx.1])
  rw [stretch, hat, min_eq_right (h1.trans h2), min_eq_right h1, max_eq_right h0]
  field_simp
  ring

theorem stretch_center {l u c : ℝ} (hl : l < c) (hu : c < u) (d : ℝ) :
    stretch l u c d c = d := by
  rw [stretch_left hl hu ⟨hl.le, le_rfl⟩, div_self (sub_ne_zero.mpr hl.ne')]
  ring

theorem stretch_inverse {l u c d : ℝ} (hc : c ∈ Ioo l u) (hd : d ∈ Ioo l u) (x : ℝ) :
    stretch l u d c (stretch l u c d x) = x := by
  rcases le_total x l with hx | hx
  · rw [stretch_below hc.1 hx, stretch_below hd.1 hx]
  rcases le_total u x with hu | hu
  · rw [stretch_above hc.2 hu, stretch_above hd.2 hu]
  rcases le_total x c with h | h
  · have h0 := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hc.1.le)
    have h1 : (x-l)/(c-l) ≤ 1 := (div_le_one (sub_pos.mpr hc.1)).mpr (by linarith)
    rw [stretch_left hc.1 hc.2 ⟨hx,h⟩, stretch_left hd.1 hd.2]
    · field_simp [sub_ne_zero.mpr hc.1.ne', sub_ne_zero.mpr hd.1.ne']
      ring
    · constructor
      · linarith [mul_nonneg h0 (sub_nonneg.mpr hd.1.le)]
      · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hd.1.le) h1]
  · have h0 := div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc.2.le)
    have h1 : (u-x)/(u-c) ≤ 1 := (div_le_one (sub_pos.mpr hc.2)).mpr (by linarith)
    rw [stretch_right hc.1 hc.2 ⟨h,hu⟩, stretch_right hd.1 hd.2]
    · field_simp [sub_ne_zero.mpr hc.2.ne', sub_ne_zero.mpr hd.2.ne']
      ring
    · constructor
      · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hd.2.le) h1]
      · linarith [mul_nonneg h0 (sub_nonneg.mpr hd.2.le)]

/-- The stretch depends continuously on its parameters even where the moving
point becomes stationary and the interval collapses. -/
theorem continuous_stretch {P : Type*} [TopologicalSpace P] {l u c d x : P → ℝ}
    (hl : Continuous l) (hu : Continuous u) (hc : Continuous c) (hd : Continuous d)
    (hx : Continuous x) (h : ∀ p, c p ≠ d p → c p ∈ Ioo (l p) (u p)) :
    Continuous (fun p => stretch (l p) (u p) (c p) (d p) (x p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases he : c p = d p
  · have hz : Tendsto (fun q => (d q - c q) * hat (l q) (u q) (c q) (x q)) (𝓝 p) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun q => |d q - c q|) (fun q => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hat_mem ..).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hat_mem ..).2
      · simpa only [Pi.sub_apply, he, sub_self, abs_zero] using ((hd.sub hc).abs.continuousAt (x := p)).tendsto
    simpa only [ContinuousAt, stretch, he, sub_self, zero_mul, add_zero] using hx.continuousAt.tendsto.add hz
  · have hI := h p he
    delta stretch hat
    fun_prop (disch := first | exact sub_ne_zero.mpr hI.1.ne' | exact sub_ne_zero.mpr hI.2.ne')

end Submission.Lib.KirbyIsotopy
