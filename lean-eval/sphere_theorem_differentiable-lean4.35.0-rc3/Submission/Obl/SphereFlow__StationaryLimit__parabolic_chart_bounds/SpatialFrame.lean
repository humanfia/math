import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Spatial
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameError

/-! Passing between stationary spatial frames and their spacetime lifts. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fieldD_eventuallyEq {X : E → E} {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    fieldD X f =ᶠ[𝓝 z] fieldD X g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun L : E →L[ℝ] ℝ => L (X y)) hy

theorem frameL_congr {X Y Z : E → E} {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    frameL X Y Z f z = frameL X Y Z g z := by
  simp only [frameL, fieldD_congr h, fieldD_congr (fieldD_eventuallyEq h)]

theorem contDiffOn_spatialField {U : Set ℝ} {Ω : Set E} {X : E → E}
    (hX : ContDiffOn ℝ ∞ X Ω) : ContDiffOn ℝ ∞ (spatialField X) (U ×ˢ Ω) := by
  exact contDiffOn_const.prodMk (hX.comp contDiffOn_snd (fun _ hp => hp.2))

theorem spatial_fieldD_eq {U : Set ℝ} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ω)) (X : E → E)
    {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ Ω) :
    fieldD (spatialField X) F (t, z) = fieldD X (fun y => F (t, y)) z :=
  fieldD_spatial_eq_fderiv ((hF.contDiffAt ((hU.prod hΩ).mem_nhds ⟨ht, hz⟩)).differentiableAt (by simp))

theorem spatial_fieldD_twice_eq {U : Set ℝ} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ω)) (X : E → E)
    {Y : E → E} (hY : ContDiffOn ℝ ∞ Y Ω)
    {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ Ω) :
    fieldD (spatialField X) (fieldD (spatialField Y) F) (t, z) =
      fieldD X (fieldD Y (fun y => F (t, y))) z := by
  rw [spatial_fieldD_eq hU hΩ (contDiffOn_fieldD (hU.prod hΩ) (contDiffOn_spatialField hY) hF) X ht hz]
  apply fieldD_congr
  filter_upwards [hΩ.mem_nhds hz] with y hy
  exact spatial_fieldD_eq hU hΩ hF Y ht hy

theorem spatial_frameL_eq {U : Set ℝ} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ω)) {X Y Z : E → E}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ Ω) :
    frameL (spatialField X) (spatialField Y) (spatialField Z) F (t, z) =
      frameL X Y Z (fun y => F (t, y)) z := by
  simp only [frameL, spatial_fieldD_twice_eq hU hΩ hF X hX ht hz,
    spatial_fieldD_twice_eq hU hΩ hF Y hY ht hz, spatial_fieldD_eq hU hΩ hF Z ht hz]

theorem spatial_frameG_eq {U : Set ℝ} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {F G : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ω)) (hG : ContDiffOn ℝ ∞ G (U ×ˢ Ω))
    (X Y : E → E) {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ Ω) :
    frameG (spatialField X) (spatialField Y) F G (t, z) =
      frameG X Y (fun y => F (t, y)) (fun y => G (t, y)) z := by
  simp only [frameG, spatial_fieldD_eq hU hΩ hF X ht hz, spatial_fieldD_eq hU hΩ hF Y ht hz,
    spatial_fieldD_eq hU hΩ hG X ht hz, spatial_fieldD_eq hU hΩ hG Y ht hz]

theorem spatial_frameQ_eq {U : Set ℝ} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ω)) (X Y : E → E)
    {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ Ω) :
    frameQ (spatialField X) (spatialField Y) F (t, z) = frameQ X Y (fun y => F (t, y)) z := by
  simp only [frameQ, spatial_fieldD_eq hU hΩ hF X ht hz, spatial_fieldD_eq hU hΩ hF Y ht hz]

theorem spatial_frameH_eq {U : Set ℝ} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ω)) {X Y : E → E}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ Ω) :
    frameH (spatialField X) (spatialField Y) F (t, z) = frameH X Y (fun y => F (t, y)) z := by
  simp only [frameH, spatial_fieldD_twice_eq hU hΩ hF X hX ht hz,
    spatial_fieldD_twice_eq hU hΩ hF X hY ht hz, spatial_fieldD_twice_eq hU hΩ hF Y hX ht hz,
    spatial_fieldD_twice_eq hU hΩ hF Y hY ht hz]

theorem spatial_commutator_eq {U : Set ℝ} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ω)) {X Y Z W : E → E}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hW : ContDiffOn ℝ ∞ W Ω)
    {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ Ω) :
    fieldD (spatialField W) (frameL (spatialField X) (spatialField Y) (spatialField Z) F) (t, z) -
      frameL (spatialField X) (spatialField Y) (spatialField Z) (fieldD (spatialField W) F) (t, z) =
    fieldD W (frameL X Y Z (fun y => F (t, y))) z -
      frameL X Y Z (fieldD W (fun y => F (t, y))) z := by
  have hL := contDiffOn_frameL (hU.prod hΩ) (contDiffOn_spatialField hX)
    (contDiffOn_spatialField hY) (contDiffOn_spatialField hZ) hF
  have hD := contDiffOn_fieldD (hU.prod hΩ) (contDiffOn_spatialField hW) hF
  rw [spatial_fieldD_eq hU hΩ hL W ht hz, spatial_frameL_eq hU hΩ hD hX hY ht hz]
  congr 1
  · apply fieldD_congr
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact spatial_frameL_eq hU hΩ hF hX hY ht hy
  · apply frameL_congr
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact spatial_fieldD_eq hU hΩ hF W ht hy

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
