import Submission.Obl.Surgery__localizedTetrahedronTori.SmoothPhysicalPair
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalFarChart
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! The polar three-form, collision frame, and single-endpoint exterior
coordinates for the actual four physical switch choices. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice PhysicalSurgerySystem PairMapPolar Set Filter Topology Function
open Submission.Lib TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

variable (S : PhysicalSurgerySystem.System)

private theorem enlarged_bounded (i : Fin 4) (c : LeafColor) {x : E}
    (hx : x ∈ (placed S i).enlarged c) : ‖x‖ < 1/2 := by
  rw [enlarged_eq] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  exact S.disk.bounded i u ⟨hu.1,hu.2.1,fun _ h ↦ by contradiction⟩

theorem input_fixed (a b : Bool) {x : E} (hx : 1/2 < ‖x‖) : input S a b x = x := by
  apply (change S a b).symm_fixed
  change x ∉ (first S a).room ∪ (second S b).room
  simp only [first,second,ResidualCharts.Cut.toggle_room,mem_union,not_or]
  exact ⟨fun h ↦ hx.not_gt (enlarged_bounded S 0 .peg h),
    fun h ↦ hx.not_gt (enlarged_bounded S 1 .mark h)⟩

namespace Selection
variable {S} (F : Selection S) (a b : Bool)

private def readAt (S : PhysicalSurgerySystem.System) (a b : Bool) (z : Base × E) := input S a b z.2

private theorem fixed_readAt : FixedCollar (readAt S a b) :=
  fun _ _ hx ↦ input_fixed S a b hx

private theorem physical_chart_eq : F.chartPair (times a b) (readAt S a b) Prod.snd = F.physicalPair a b := by
  funext ⟨q,x,y⟩
  rw [F.physical_eq]
  simp only [chartPair,coordPair,readAt,Prod.map,Prod.eta]

def farField := F.chartFar (times a b) (readAt S a b) Prod.snd

theorem smooth_farField : ContDiff ℝ ∞ (F.farField a b) :=
  F.smooth_chartFar (times a b) (write := Prod.snd) (fixed_readAt (S := S) a b) (by
    rw [F.physical_chart_eq]; exact F.smooth_physicalPair a b)

theorem farField_fixed (q : Base) {x : E} (hx : 1/2 < ‖x‖) : F.farField a b (q,x) = x := by
  have h := F.chartFar_fixed (times a b) (S := S) (write := Prod.snd) (fixed_readAt (S := S) a b)
    (fun _ _ _ ↦ rfl)
  exact h q x hx

theorem physical_exterior : ∃ R > (1:ℝ), ∀ z : PairChart, R < max ‖z.2.1‖ ‖z.2.2‖ →
    F.physicalPair a b z = coordPair (F.farField a b) z.1 z.2 := by
  rw [← F.physical_chart_eq a b]
  exact F.chartPair_exterior (times a b) (write := Prod.snd) (fixed_readAt (S := S) a b)

def frame (z : Base × E) : E →L[ℝ] E := normal (F.physicalPair a b) z

theorem smooth_frame : ContDiff ℝ ∞ (F.frame a b) := smooth_normal (F.smooth_physicalPair a b)

theorem frame_fixed (q : Base) {x : E} (hx : 1/2 < ‖x‖) :
    F.frame a b (q,x) = ContinuousLinearMap.id ℝ E := by
  rw [frame,← F.physical_chart_eq a b]
  exact F.normal_collar (times a b) (write := Prod.snd) (fixed_readAt (S := S) a b)
    (fun _ _ _ ↦ rfl) (by rw [F.physical_chart_eq]; exact F.smooth_physicalPair a b) q hx

/-- The same ambient family evaluates both points near each collision.
The smooth dependence on their common control drops out of the normal. -/
theorem frame_eq_of_common (q : Base) (x : E) (C : CommonFamily)
    (hc : ∀ᶠ u in 𝓝 x, ∀ q y, F.output a b (q,u,y) = C.eval (q,u,y)) :
    F.frame a b (q,x) = fderiv ℝ (C.family (C.control (q,x,x))) x := by
  let c (y : E) := C.control (q,x,y)
  let f (w : Parameters × E) := C.family w.1 w.2
  have hs : ContDiff ℝ ∞ c := C.smooth_control.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h : ∀ᶠ y in 𝓝 x, F.physicalPair a b (q,x,y) = (f (c y,x),f (c y,y)) := by
    filter_upwards [hc] with y hy
    simp only [physicalPair,Prod.swap_prod_mk,Prod.mk.injEq,f,c]
    refine ⟨hc.self_of_nhds q y,(hy q x).trans ?_⟩
    exact congrArg (fun v ↦ C.family v y) (C.symmetric q (x,y))
  exact normal_common (F.smooth_physicalPair a b) q x (f := f) (c := c)
    (C.smooth_family.differentiable (by simp) _) (hs.differentiable (by simp) x) h

theorem frame_bijective (q : Base) (x : E) : Bijective (F.frame a b (q,x)) := by
  obtain ⟨C,hC⟩ := F.common_at a b x
  rw [F.frame_eq_of_common a b q x C hC]
  have h := (C.family (C.control (q,x,x))).isInvertible_mfderiv (x := x) (by simp)
  rw [mfderiv_eq_fderiv] at h
  exact h.bijective

def form := angular (F.physicalPair a b)

theorem smooth_form {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (F.form a b) z :=
  smooth_angular (F.smooth_physicalPair a b) (vector_nonzero (F.smooth_physicalPair a b) (fun _ _ ↦ rfl)
    (fun w hw ↦ F.physical_distinct a b w.1 hw) (F.frame_bijective a b _ _).1 hu)

theorem interior_form {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    interior (F.form a b) z = pull (gap (F.physicalPair a b)) DiskAngular.normalizedAngular z :=
  interior_angular (F.smooth_physicalPair a b) (fun _ _ ↦ rfl) (fun w hw ↦ F.physical_distinct a b w.1 hw) hn

theorem closed_form {z : PairChart} (hn : z.2.1 ≠ z.2.2) : extDeriv (interior (F.form a b)) z = 0 :=
  closed (F.smooth_physicalPair a b) (fun _ _ ↦ rfl) (fun w hw ↦ F.physical_distinct a b w.1 hw) hn

theorem symmetric_form {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    pull swap (interior (F.form a b)) z = interior (F.form a b) z :=
  symmetric (F.smooth_physicalPair a b) (fun _ _ ↦ rfl) (fun w hw ↦ F.physical_distinct a b w.1 hw)
    (fun w ↦ F.physical_swap a b w.1 w.2) hn

theorem collision_form {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull boundary (F.form a b) z = pull (fun w : PairChart ↦ F.frame a b (w.1,w.2.1) w.2.2)
      DiskAngular.normalizedAngular z :=
  collision (F.smooth_physicalPair a b) hu (F.frame_bijective a b ..).1

theorem exterior_form : ∃ R > (1:ℝ), ∀ z : PairChart, z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior (F.form a b) z = pull (FramedTorusCharts.chord (F.farField a b)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := F.physical_exterior a b
  refine ⟨R,hR,fun z hn he ↦ ?_⟩
  rw [F.interior_form a b hn]
  apply map_germ
  have hc : Continuous (fun w : PairChart ↦ max ‖w.2.1‖ ‖w.2.2‖) :=
    (continuous_fst.comp continuous_snd).norm.max (continuous_snd.comp continuous_snd).norm
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds he] with w hw
  exact congrArg (fun v : E × E ↦ v.2-v.1) (h w hw)

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
