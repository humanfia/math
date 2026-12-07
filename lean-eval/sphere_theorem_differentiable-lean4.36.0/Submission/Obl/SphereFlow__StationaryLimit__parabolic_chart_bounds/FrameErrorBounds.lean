import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameError

/-! A common constant for all lower-order terms of the frame evolution. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem compact_frame_error_bounds {Ω Q : Set R2} (hΩ : IsOpen Ω)
    (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) (X Y Z : R2 → R2) (K : R2 → ℝ)
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hlin : ∀ z ∈ Ω, LinearIndependent ℝ ![X z, Y z]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R2 → ℝ, ContDiffOn ℝ ∞ f Ω → ∀ z ∈ Q,
      |fieldD X (frameL X Y Z f) z - frameL X Y Z (fieldD X f) z| ≤
        C * (Real.sqrt (frameH X Y f z) + Real.sqrt (frameQ X Y f z)) ∧
      |fieldD Y (frameL X Y Z f) z - frameL X Y Z (fieldD Y f) z| ≤
        C * (Real.sqrt (frameH X Y f z) + Real.sqrt (frameQ X Y f z)) ∧
      |fieldD Z f z| ≤ C * Real.sqrt (frameQ X Y f z) ∧
      |K z| ≤ C ∧ |fieldD X K z| ≤ C ∧ |fieldD Y K z| ≤ C := by
  have hlin' : ∀ z ∈ Ω, LinearIndependent ℝ ![Y z, X z] := by
    intro z hz
    convert! (hlin z hz).comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective using 1
    ext i
    fin_cases i <;> simp
  obtain ⟨B₁, hB₁, hc₁⟩ := compact_frame_commutator_bound hΩ hQ hQΩ X Y Z hX hY hZ hlin
  obtain ⟨B₂, hB₂, hc₂⟩ := compact_frame_commutator_bound hΩ hQ hQΩ Y X Z hY hX hZ hlin'
  obtain ⟨B₃, hB₃, hc₃⟩ := compact_frame_direction_bound hQ hQΩ X Y Z hX hY hZ hlin
  let a : Fin 3 → R2 → ℝ := ![K, fieldD X K, fieldD Y K]
  have ha : ∀ i, ContDiffOn ℝ ∞ (a i) Ω := by
    intro i
    fin_cases i
    · exact hK
    · exact contDiffOn_fieldD hΩ hX hK
    · exact contDiffOn_fieldD hΩ hY hK
  obtain ⟨B₄, hB₄, hc₄⟩ := compact_finite_scalar_bounds hQ a (fun i => (ha i).continuousOn.mono hQΩ)
  let C := B₁ + B₂ + B₃ + B₄
  have hB₄0 : 0 ≤ B₄ := zero_le_one.trans hB₄
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb1 : B₁ ≤ C := by dsimp [C]; linarith
  have hb2 : B₂ ≤ C := by dsimp [C]; linarith
  have hb3 : B₃ ≤ C := by dsimp [C]; linarith
  have hb4 : B₄ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro f hf z hz
  have hc2 := hc₂ f hf z hz
  have hLeq (g : R2 → ℝ) : frameL Y X Z g = frameL X Y Z g := by
    funext y
    dsimp [frameL]
    ring
  rw [hLeq f, hLeq (fieldD Y f),
    show frameH Y X f z = frameH X Y f z by dsimp [frameH]; ring,
    show frameQ Y X f z = frameQ X Y f z by dsimp [frameQ]; ring] at hc2
  refine ⟨(hc₁ f hf z hz).trans (mul_le_mul_of_nonneg_right hb1 (by positivity)),
    hc2.trans (mul_le_mul_of_nonneg_right hb2 (by positivity)),
    (hc₃ f z hz).trans (mul_le_mul_of_nonneg_right hb3 (Real.sqrt_nonneg _)),
    (hc₄ 0 z hz).trans hb4, (hc₄ 1 z hz).trans hb4, (hc₄ 2 z hz).trans hb4⟩

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
