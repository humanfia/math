import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelFrames

/- Adapted from this LOT tree, o003, x0014 at ca11e08, PanelCollision.lean. -/

/-! # Collision trace of the framed radial cylinder -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCollision

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold

noncomputable section

def vector (A : PanelFrames.Field) (z : PairChart) := A (z.1,z.2.1) z.2.2

theorem smooth_vector {A : PanelFrames.Field} (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (vector A) :=
  (ha.comp (f := fun w : PairChart ↦ (w.1,w.2.1)) (by fun_prop)).clm_apply (by fun_prop)

def Trace (a : ThreeForm PolarChart) (A : PanelFrames.Field) :=
  ∀ z : PairChart, z.1 ∈ square → z.2.2 ≠ 0 →
    pull FamilyCollision.normalizedCollision a z = pull (vector A) DiskAngular.normalizedAngular z

theorem Trace.radial {a : ThreeForm PolarChart} {A : PanelFrames.Field} (ha : Trace a A) (hA : ContDiff ℝ ∞ A)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hm : ∀ s, h s ∈ Icc 0 1) :
    Trace (pull (polar h) a) (PanelFrames.radial h A) := by
  intro z hq hu
  rw [collision_radial hh a hu,pull_eq_of_value (pair h) (x := z) (ha _ ⟨hm _,hq.2⟩ hu)]
  exact AngularPullback.pull_comp _ ((smooth_pair hh).differentiable (by simp) _) ((smooth_vector hA).differentiable (by simp) _)

theorem Trace.fiber {a : ThreeForm PolarChart} {A : PanelFrames.Field} (ha : Trace a A) (hA : ContDiff ℝ ∞ A)
    (T : CutTorus) : Trace (pull (fiberPolar T) a) (PanelFrames.fiber T A) := by
  intro z hq hu
  rw [fiber_collision T a hu,pull_eq_of_value (tangent T) (x := z) (ha _ hq (tangent_ne T hu))]
  exact AngularPullback.pull_comp _ ((smooth_tangent T).differentiable (by simp) _) ((smooth_vector hA).differentiable (by simp) _)

theorem Trace.canonical {a : ThreeForm PolarChart} {A : PanelFrames.Field} (ha : Trace a A) :
    Trace (CanonicalPolar.canonical a) A := by
  intro z hq hu
  unfold CanonicalPolar.canonical
  rw [AngularPullback.pull_comp _ ((FamilyCollision.smooth_normalizedCollision hu).differentiableAt (by simp))
    ((CanonicalPolar.smooth_normalizePolar (z := FamilyCollision.normalizedCollision z) ((normalize_eq_zero_iff _).not.mpr hu)).differentiableAt (by simp))]
  have he : CanonicalPolar.normalizePolar ∘ FamilyCollision.normalizedCollision = FamilyCollision.normalizedCollision := by
    funext w
    simp [CanonicalPolar.normalizePolar,FamilyCollision.normalizedCollision,normalize_normalize]
  rw [he,ha _ hq hu]

variable {T : CutTorus}

theorem cap_trace (H : CutCap.Filling T) : Trace (RelativeCutCap.form H) (CutCap.capFrame H) :=
  fun _ ↦ RelativeCutCap.collision H

theorem vector_eq_on {A B : PanelFrames.Field} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (he : ∀ w : Base × E, w.1.1 ∈ S → A w = B w) {z : PairChart} (hz : z.1.1 ∈ S) :
    pull (vector A) DiskAngular.normalizedAngular z = pull (vector B) DiskAngular.normalizedAngular z := by
  let U : Set PairChart := (S ×ˢ univ) ×ˢ univ
  have hU : UniqueDiffOn ℝ U := (hS.prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have hu : z ∈ U := ⟨⟨hz,trivial⟩,trivial⟩
  apply RayForms.pull_eqOn _ ((smooth_vector hA).differentiable (by simp) _) ((smooth_vector hB).differentiable (by simp) _)
    (hU z hu) hu
  intro w hw
  exact congrArg (fun M : E →L[ℝ] E ↦ M w.2.2) (he (w.1,w.2.1) hw.1.1)

theorem on_strip (H : CutCap.Filling T) {a : ThreeForm PolarChart} {A : PanelFrames.Field}
    (ha : PanelRegularity.Regular a) (hA : ContDiff ℝ ∞ A) (hc : Trace a A) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hform : ∀ w : PairChart, w.1.2 ∈ Icc 0 1 → w.1.1 ∈ S → w.2.1 ≠ w.2.2 → interior (CutPanels.form H) w = interior a w)
    (hframe : ∀ w : Base × E, w.1.1 ∈ S → PanelFrames.frame H w = A w)
    {z : PairChart} (hs : z.1.1 ∈ S) (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull FamilyCollision.normalizedCollision (CutPanels.form H) z =
    pull (vector (PanelFrames.frame H)) DiskAngular.normalizedAngular z := by
  have he : ∀ w : PairChart, w.1 = z.1 → w.2.1 ≠ w.2.2 → interior (CutPanels.form H) w = interior a w := by
    intro w hw hd
    exact hform w (hw.symm ▸ hq.2) (hw.symm ▸ hs) hd
  exact (PanelRegularity.collision_agree (PanelRegularity.regular H) ha hq hu he).trans
    ((hc z hq hu).trans (vector_eq_on (PanelFrames.smooth H) hA hS hframe hs).symm)

theorem collision (H : CutCap.Filling T) : Trace (CutPanels.form H) (PanelFrames.frame H) := by
  have hC : PanelRegularity.Regular (RelativeCutCap.form H) := fun _ hz ↦ RelativeCutCap.regular H hz
  have hframe := CutCap.smooth_capFrame H
  intro z hq hu
  by_cases hl : z.1.1 ≤ 1/3
  · apply on_strip H (hC.radial smooth_leftClock left_mem) (PanelFrames.smooth_radial smooth_leftClock hframe)
      ((cap_trace H).radial hframe smooth_leftClock left_mem) (uniqueDiffOn_Iic (1/3)) _ _ hl hq hu
    · exact fun _ ht h hd ↦ on_left H ht h hd
    · exact fun _ h ↦ PanelFrames.frame_left H h
  by_cases hr : 2/3 ≤ z.1.1
  · have hR : PanelRegularity.Regular (right H) := (hC.radial smooth_rightClock right_mem).pull
      (fun _ h ↦ smooth_fiberPolar T h.2.2) (fun _ ↦ valid_fiberPolar T)
    have hF := PanelFrames.smooth_radial smooth_rightClock hframe
    apply on_strip H hR (PanelFrames.smooth_fiber T hF)
      (((cap_trace H).radial hframe smooth_rightClock right_mem).fiber hF T) (uniqueDiffOn_Ici (2/3)) _ _ hr hq hu
    · exact fun _ ht h hd ↦ on_right H ht h hd
    · exact fun _ h ↦ PanelFrames.frame_right H h
  · have hT : Trace T.form T.frame := T.collision
    apply on_strip H ((PanelRegularity.canonical_torus T).radial smooth_middleClock middle_mem)
      (PanelFrames.smooth_radial smooth_middleClock T.smooth_frame)
      (hT.canonical.radial T.smooth_frame smooth_middleClock middle_mem) (uniqueDiffOn_Icc (by norm_num : (1/3:ℝ) < 2/3))
      _ _ ⟨le_of_not_ge hl,le_of_not_ge hr⟩ hq hu
    · exact fun _ ht h hd ↦ on_middle H ht h.1 h.2 hd
    · exact fun _ h ↦ PanelFrames.frame_middle H h.1 h.2

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCollision
