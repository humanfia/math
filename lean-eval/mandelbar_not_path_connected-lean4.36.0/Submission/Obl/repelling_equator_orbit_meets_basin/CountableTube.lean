import Submission.Port.RealIrreducible
import Mathlib

open Complex Set Filter Topology Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- A point off a closed countable planar set has a bounded convex neighborhood
avoiding that set and reaching beyond any prescribed circle. -/
lemma convex_tube_avoiding_countable {P : Set ℂ} (hPc : P.Countable)
    (hP : IsClosed P) {q : ℂ} (hq : q ∉ P) (B : ℝ) :
    ∃ D : Set ℂ, IsOpen D ∧ Convex ℝ D ∧ Bornology.IsBounded D ∧
      q ∈ D ∧ Disjoint D P ∧ ∃ v ∈ D, B < ‖v‖ := by
  obtain ⟨t, ht⟩ := (hPc.image (fun p : ℂ => (p - q).im / (p - q).re)).dense_compl ℝ |>.nonempty
  let L : ℝ → ℂ := fun r => q + (r : ℂ) * (1 + (t : ℂ) * I)
  have hL (r : ℝ) : L r ∉ P := by
    intro hp
    by_cases hr : r = 0
    · exact hq (by simpa [L, hr] using hp)
    · apply ht
      refine ⟨L r, hp, ?_⟩
      simp [L, div_eq_iff hr, mul_comm]
  let distance : ℝ := B + 1 + |q.re|
  let v : ℂ := L distance
  have hv : B < ‖v‖ := by
    have he : v.re = q.re + distance := by simp [v, L]
    have ha := neg_abs_le q.re
    have hn := re_le_norm v
    rw [he] at hn
    dsimp [distance] at hn
    linarith
  have hseg : segment ℝ q v ⊆ Pᶜ := by
    rw [segment_eq_image']
    rintro _ ⟨r, _, rfl⟩
    have he : q + r • (v - q) = L (r * distance) := by
      simp [v, L, Complex.real_smul, ofReal_mul]
      ring
    change q + r • (v - q) ∈ Pᶜ
    rw [he]
    exact hL _
  have hcompact : IsCompact (segment ℝ q v) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hcompact.exists_thickening_subset_open
    hP.isOpen_compl hseg
  let D := thickening δ (segment ℝ q v)
  have hcontain : segment ℝ q v ⊆ D := self_subset_thickening hδ _
  exact ⟨D, isOpen_thickening, (convex_segment q v).thickening δ,
    hcompact.isBounded.thickening,
    hcontain (left_mem_segment ℝ q v),
    disjoint_left.mpr (fun p hp hpP => hsub hp hpP),
    v, hcontain (right_mem_segment ℝ q v), hv⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
