import Submission.Lib.TetrahedronTorus

/-!
# Framed configuration integrals before choosing a marking

A torus chart may come with a path of framings at its distinguished fiber
and its own smooth displacement at infinity. The spatial support of the
path and the displacement is uniform. Both displacement coordinates glue
along the same cut as the frame and form.

Adapted from: here:o050
-/

namespace Submission.Lib.FramedTorusCharts

open TetrahedronIntegral TetrahedronTorus MeasureTheory Set NormedSpace
open scoped ContDiff Manifold

noncomputable section

abbrev Mat := E →L[ℝ] E

structure Marking (a : E → Mat) where
  path : ℝ × E → Mat
  smooth : ContDiff ℝ ∞ path
  invertible : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Function.Bijective (path (t,x))
  start : ∀ x, path (0,x) = ContinuousLinearMap.id ℝ E
  finish : ∀ x, path (1,x) = a x
  collar : ∃ r < (1:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ x : E, r < ‖x‖ →
    path (t,x) = ContinuousLinearMap.id ℝ E

/-- The two spatial points may use a base-dependent displacement when
one of them escapes. The resulting three-form includes the base slots. -/
def chord (f : Base × E → E) (p : PairChart) := f (p.1,p.2.2) - f (p.1,p.2.1)

structure Chart where
  clutch : ℝ → E ≃ₘ[ℝ] E
  periodic_clutch : Function.Periodic clutch 1
  smooth_clutch : ContDiff ℝ ∞ (fun z : ℝ × E ↦ clutch z.1 z.2)
  frame : Base × E → Mat
  smooth_frame : ContDiff ℝ ∞ frame
  periodic_frame : ∀ s x, Function.Periodic (fun t ↦ frame ((s,t),x)) 1
  frame_bijective : ∀ q ∈ square, ∀ x, Function.Bijective (frame (q,x))
  marking : Marking (fun x ↦ frame ((0,0),x))
  frame_seam : ∀ t x, frame ((1,t),x) = (frame ((0,t),clutch t x)).comp (fderiv ℝ (clutch t) x)
  far : Base × E → E
  smooth_far : ContDiff ℝ ∞ far
  periodic_far : ∀ s x, Function.Periodic (fun t ↦ far ((s,t),x)) 1
  far_seam : ∀ t x, far ((1,t),x) = far ((0,t),clutch t x)
  collar : ∃ r < (1:ℝ), ∀ q ∈ square, ∀ x : E, r < ‖x‖ → clutch q.2 x = x ∧
    frame (q,x) = ContinuousLinearMap.id ℝ E ∧ far (q,x) = x
  form : ThreeForm PolarChart
  periodic_form : ∀ s x ρ u, Function.Periodic (fun t ↦ form ((s,t),x,ρ,u)) 1
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ form z
  closed : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → extDeriv (interior form) z = 0
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior form) z = interior form z
  collision : ∀ z : PairChart, z.1 ∈ square → z.2.2 ≠ 0 →
    pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) form z =
      pull (fun w : PairChart ↦ frame (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z
  exterior : ∃ R > (1:ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ → interior form z = pull (chord far) DiskAngular.normalizedAngular z
  seam : ∀ z : ℝ × (E × E), z.2.1 ≠ z.2.2 →
    pull (fun w : ℝ × (E × E) ↦ ((1,w.1),w.2)) (interior form) z =
      pull (fun w : ℝ × (E × E) ↦ ((0,w.1),clutch w.1 w.2.1,clutch w.1 w.2.2)) (interior form) z

namespace Chart

def period (T : Chart) : ℝ := ∫ z in configurations, density T.form z

def labelledPeriod (T : Chart) (U : Regions) : ℝ :=
  ∫ z in TetrahedronLocalization.chamber U.piece 1, density T.form z

/-- The usual cut model supplies the constant marking path and linear
exterior interpolation. -/
def ofCutTorus (T : CutTorus) : Chart where
  clutch := T.clutch
  periodic_clutch := T.periodic_clutch
  smooth_clutch := T.smooth_clutch
  frame := T.frame
  smooth_frame := T.smooth_frame
  periodic_frame := T.periodic_frame
  frame_bijective := T.frame_bijective
  marking := ⟨fun _ ↦ ContinuousLinearMap.id ℝ E,contDiff_const,
    fun _ _ _ ↦ Function.bijective_id,fun _ ↦ rfl,fun x ↦ (T.marked x).symm,
    0,zero_lt_one,fun _ _ _ _ ↦ rfl⟩
  frame_seam := T.frame_seam
  far z := z.2 + z.1.1 • (T.clutch z.1.2 z.2 - z.2)
  smooth_far := contDiff_snd.add ((contDiff_fst.comp contDiff_fst).smul
    ((T.smooth_clutch.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))
  periodic_far s x t := congrArg (fun g : E ≃ₘ[ℝ] E ↦ x + s • (g x - x)) (T.periodic_clutch t)
  far_seam t x := by simp
  collar := by
    obtain ⟨r,hr,h⟩ := T.collar
    refine ⟨r,hr,fun q hq x hx ↦ ?_⟩
    obtain ⟨hc,hf⟩ := h q hq x hx
    exact ⟨hc,hf,by rw [hc,sub_self,smul_zero,add_zero]⟩
  form := T.form
  periodic_form := T.periodic_form
  smooth := T.smooth
  closed := T.closed
  symmetric := T.symmetric
  collision := T.collision
  exterior := T.exterior
  seam := T.seam

theorem period_ofCutTorus (T : CutTorus) : (ofCutTorus T).period = TetrahedronTorus.period T := rfl

end Chart
end
end Submission.Lib.FramedTorusCharts
