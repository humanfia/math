import Submission.Obl.Surgery__cutTorusClutchingPeriod.SpokeOverlap

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

open Submission.Lib TetrahedronIntegral TetrahedronTorus NormedSpace Set Filter Topology
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {Y W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def gluedValue (v : Base × Y → W) (z : Base × Y) :=
  blend z.1 (v (low z.1,z.2)) (v (high z.1,z.2))

theorem gluedValue_eq {v : Base × Y → W}
    (hp : ∀ s x, Function.Periodic (fun t ↦ v ((s,t),x)) 1)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, v ((0,t),x) = v ((0,0),x))
    {b : Bool} {q : Base} (hv : valid b q) (x : Y) : gluedValue v (q,x) = v (panel b q,x) := by
  have he := blend_eq (W := W) hv (value_overlap hp hc x)
  cases b <;> exact he

theorem smooth_gluedValue [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : Base × Y → W} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (gluedValue v) := by
  unfold gluedValue blend
  have h₀ := hv.comp (smooth_liftBase (Y := Y) smooth_low)
  have h₁ := hv.comp (smooth_liftBase (Y := Y) smooth_high)
  have hm := smooth_mix.comp (contDiff_fst.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Base × Y → Base)))
  exact ((contDiff_const.sub hm).smul h₀).add (hm.smul h₁)

variable {T : CutTorus} (D : RadialCylinder T)

theorem frame_eq {b : Bool} {q : Base} (hv : valid b q) (x : E) :
    gluedValue D.frame (q,x) = D.frame (panel b q,x) :=
  gluedValue_eq D.periodic_frame (fun t ht x ↦ (D.center_frame t ht x).trans
    (D.center_frame 0 (left_mem_Icc.mpr zero_le_one) x).symm) hv x

theorem coord_eq {b : Bool} {q : Base} (hv : valid b q) (x : E) :
    gluedValue D.coord (q,x) = D.coord (panel b q,x) :=
  gluedValue_eq D.periodic_coord (fun t ht x ↦ (D.center_coord t ht x).trans
    (D.center_coord 0 (left_mem_Icc.mpr zero_le_one) x).symm) hv x

def gluedForm (z : PolarChart) :=
  blend z.1 (pull (liftBase low) D.form z) (pull (liftBase high) D.form z)

theorem gluedForm_smooth {z : PolarChart} (hr : 0 ≤ z.2.2.1) (hu : ‖z.2.2.2‖ = 1) :
    ContDiffAt ℝ ∞ (gluedForm D) z := by
  have hm := (smooth_mix.comp (contDiff_fst.comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : PolarChart → Base)))).contDiffAt (x := z)
  apply ((contDiffAt_const.sub hm).smul _).add (hm.smul _)
  · exact smoothAt_pull (f := liftBase low) (D.smooth _ (low_mem _) hr hu) (smooth_liftBase smooth_low).contDiffAt
  · exact smoothAt_pull (f := liftBase high) (D.smooth _ (high_mem _) hr hu) (smooth_liftBase smooth_high).contDiffAt

theorem pull_gluedForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → PolarChart) (z : X) :
    pull f (gluedForm D) z = blend (f z).1 (pull f (pull (liftBase low) D.form) z)
      (pull f (pull (liftBase high) D.form) z) := by
  unfold gluedForm blend
  rw [pull_add,pull_smul,pull_smul]

theorem glued_interior {b : Bool} {z : PairChart} (hv : valid b z.1) (hd : z.2.1 ≠ z.2.2) :
    interior (gluedForm D) z = pull (liftBase (panel b)) (interior D.form) z := by
  change pull pairPolar _ _ = _
  rw [pull_gluedForm]
  change blend z.1 (interior (pull _ D.form) z) (interior (pull _ D.form) z) = _
  rw [interior_liftBase smooth_low _ hd,interior_liftBase smooth_high _ hd]
  have he := blend_eq hv (fun l r ↦ pair_overlap D l r hd)
  cases b <;> exact he

private theorem smooth_interior {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (interior D.form) z :=
  smoothAt_pull (f := pairPolar) (D.smooth _ hq (norm_nonneg _)
    (norm_normalize (sub_ne_zero.mpr hd.symm))) (smoothAt_pairPolar hd)

theorem glued_closed {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    extDeriv (interior (gluedForm D)) z = 0 := by
  obtain ⟨b,hv⟩ := exists_valid z.1
  have ho : IsOpen {w : PairChart | w.2.1 ≠ w.2.2} := isOpen_ne_fun
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have he : interior (gluedForm D) =ᶠ[𝓝 z] pull (liftBase (panel b)) (interior D.form) := by
    filter_upwards [((open_valid b).preimage continuous_fst).mem_nhds hv,ho.mem_nhds hd]
      with w hw hn using glued_interior D hw hn
  rw [he.extDeriv_eq]
  exact closed_pull (smooth_liftBase (smooth_panel b)).contDiffAt
    (smooth_interior D (z := liftBase (panel b) z) (panel_mem ..) hd)
    (D.closed _ (panel_mem ..) hd)

def swap (z : PairChart) : PairChart := (z.1,z.2.swap)

theorem smooth_swap : ContDiff ℝ ∞ swap := by unfold swap Prod.swap; fun_prop

theorem glued_symmetric {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull swap (interior (gluedForm D)) z = interior (gluedForm D) z := by
  obtain ⟨b,hv⟩ := exists_valid z.1
  let f := liftBase (Y := E × E) (panel b)
  have df := (smooth_liftBase (Y := E × E) (smooth_panel b)).differentiable (by simp)
  rw [pull_eq_at swap (glued_interior D (z := swap z) hv hd.symm),glued_interior D hv hd]
  refine (pull_commute (interior D.form) (f := swap) (B := f) (A := f) (g := swap) rfl
    (smooth_swap.differentiable (by simp) _) (df _) (df _) (smooth_swap.differentiable (by simp) _)).trans ?_
  exact pull_eq_at f (D.symmetric _ (panel_mem ..) hd)

def boundary (z : PairChart) : PolarChart := (z.1,z.2.1,0,normalize z.2.2)
def frameDirection (F : Base × E → E →L[ℝ] E) (z : PairChart) := F (z.1,z.2.1) z.2.2

theorem smoothAt_boundary {z : PairChart} (hu : z.2.2 ≠ 0) : ContDiffAt ℝ ∞ boundary z := by
  have h := (smooth_normalize hu).comp (f := fun w : PairChart ↦ w.2.2) z (by fun_prop)
  unfold boundary
  fun_prop

theorem smooth_frameDirection {F : Base × E → E →L[ℝ] E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (frameDirection F) := by unfold frameDirection; fun_prop

theorem collision_panel (b : Bool) {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull boundary (pull (liftBase (panel b)) D.form) z =
      pull (frameDirection D.frame ∘ liftBase (panel b)) DiskAngular.normalizedAngular z := by
  let L := liftBase (Y := E × E) (panel b)
  have dL := (smooth_liftBase (Y := E × E) (smooth_panel b)).differentiable (by simp)
  have he : pull boundary D.form (L z) =
      pull (frameDirection D.frame) DiskAngular.normalizedAngular (L z) := D.collision _ (panel_mem ..) hu
  exact (pull_commute D.form (f := boundary) (B := liftBase (panel b)) (A := L) (g := boundary)
    rfl ((smoothAt_boundary hu).differentiableAt (by simp)) ((smooth_liftBase (smooth_panel b)).differentiable (by simp) _)
    (dL _) ((smoothAt_boundary (z := L z) hu).differentiableAt (by simp))).trans
    ((pull_eq_at L he).trans (pull_compose _ (dL _) ((smooth_frameDirection D.smooth_frame).differentiable (by simp) _)))

theorem frame_panel_germ {b : Bool} {z : PairChart} (hv : valid b z.1) :
    frameDirection (gluedValue D.frame) =ᶠ[𝓝 z] frameDirection D.frame ∘ liftBase (panel b) := by
  filter_upwards [((open_valid b).preimage continuous_fst).mem_nhds hv] with w hw
  exact DFunLike.congr_fun (frame_eq D hw w.2.1) w.2.2

theorem pull_frame_panel {b : Bool} {z : PairChart} (hv : valid b z.1) :
    pull (frameDirection (gluedValue D.frame)) DiskAngular.normalizedAngular z =
      pull (frameDirection D.frame ∘ liftBase (panel b)) DiskAngular.normalizedAngular z := by
  have h := frame_panel_germ D hv
  simp only [pull, h.self_of_nhds, h.fderiv_eq]

theorem glued_collision {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull boundary (gluedForm D) z = pull (frameDirection (gluedValue D.frame)) DiskAngular.normalizedAngular z := by
  rw [pull_gluedForm]
  change blend z.1 (pull boundary (pull (liftBase (panel false)) D.form) z)
    (pull boundary (pull (liftBase (panel true)) D.form) z) = _
  rw [collision_panel D false hu,collision_panel D true hu]
  let v (b : Bool) := pull (frameDirection D.frame ∘ liftBase (panel b)) DiskAngular.normalizedAngular z
  have hh (hl : 3/8 < z.1.1) (hr : z.1.1 < 5/8) : v false = v true :=
    (pull_frame_panel D (b := false) hr).symm.trans (pull_frame_panel D (b := true) hl)
  change blend z.1 (v false) (v true) = _
  by_cases hl : z.1.1 ≤ 3/8
  · rw [blend,mix_zero hl,sub_zero,one_smul,zero_smul,add_zero]
    exact (pull_frame_panel D (b := false) (show z.1.1 < 5/8 by linarith)).symm
  by_cases hr : 5/8 ≤ z.1.1
  · rw [blend,mix_one hr,sub_self,zero_smul,one_smul,zero_add]
    exact (pull_frame_panel D (b := true) (show 3/8 < z.1.1 by linarith)).symm
  · have he := hh (lt_of_not_ge hl) (lt_of_not_ge hr)
    rw [blend,he,← add_smul, sub_add_cancel,one_smul]
    exact (pull_frame_panel D (b := true) (lt_of_not_ge hl)).symm

theorem glued_exterior : ∃ R > (1:ℝ), ∀ z : PairChart, z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior (gluedForm D) z = pull (endpointChord (gluedValue D.coord)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := D.exterior
  refine ⟨R,hR,?_⟩
  intro z hd hf
  obtain ⟨b,hv⟩ := exists_valid z.1
  let L := liftBase (Y := E × E) (panel b)
  have hs : ContDiff ℝ ∞ (endpointChord D.coord) := by
    have := D.smooth_coord
    unfold endpointChord
    fun_prop
  have he : endpointChord (gluedValue D.coord) =ᶠ[𝓝 z] endpointChord D.coord ∘ L := by
    filter_upwards [((open_valid b).preimage continuous_fst).mem_nhds hv] with w hw
    exact congrArg₂ (· - ·) (coord_eq D hw w.2.2) (coord_eq D hw w.2.1)
  exact (glued_interior D hv hd).trans ((pull_eq_at L (h (L z) (panel_mem ..) hd hf)).trans
    ((pull_compose _ ((smooth_liftBase (smooth_panel b)).differentiable (by simp) _) (hs.differentiable (by simp) _)).trans
      (by simp only [pull,he.self_of_nhds,he.fderiv_eq]; rfl)))

theorem glued_integral : (∫ z in configurations, density (gluedForm D) z) =
    ∫ z in configurations, density D.form z := by
  refine (MeasureTheory.setIntegral_congr_fun TetrahedronLocalization.measurableSet_configurations ?_).trans
    (integral_high_form D.form)
  intro z hz
  obtain ⟨b,hv⟩ := exists_valid (parameter z)
  have he : density (gluedForm D) z = density (pull (liftBase (panel b)) D.form) z := by
    unfold density
    congr 2
    funext i
    apply pull_eq_at
    have hd : (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := hz.2.ne (by fin_cases i <;> decide)
    exact (glued_interior D (z := edgeProjection i z) hv hd).trans (interior_liftBase (smooth_panel b) D.form hd).symm
  rw [he]
  cases b
  · change density (pull (liftBase low) D.form) z = _
    rw [density_base smooth_high D.form hz.2,density_base smooth_low D.form hz.2,
      det_low,det_high_zero (fun h ↦ by have h' : (parameter z).1 < 5/8 := hv; linarith [h.1.1]),zero_mul,zero_mul]
  · rfl

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
