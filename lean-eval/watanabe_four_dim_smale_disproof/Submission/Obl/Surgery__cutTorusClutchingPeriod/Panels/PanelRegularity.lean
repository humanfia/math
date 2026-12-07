import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, PanelRegularity.lean. -/

/-! # Closedness and periodicity of the assembled radial form -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelRegularity

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value closed_pull)
open scoped ContDiff Manifold

noncomputable section

def Regular (a : ThreeForm PolarChart) : Prop := ∀ z : PolarChart, CanonicalPolar.Valid z →
  ContDiffAt ℝ ∞ a z ∧ extDeriv a z = 0

theorem Regular.add {a b : ThreeForm PolarChart} (ha : Regular a) (hb : Regular b) : Regular (a+b) := by
  intro z hz
  obtain ⟨hs,hd⟩ := ha z hz
  obtain ⟨hs',hd'⟩ := hb z hz
  exact ⟨hs.add hs',by rw [extDeriv_add (hs.differentiableAt (by simp)) (hs'.differentiableAt (by simp)),hd,hd',add_zero]⟩

theorem Regular.sub {a b : ThreeForm PolarChart} (ha : Regular a) (hb : Regular b) : Regular (a-b) := by
  intro z hz
  obtain ⟨hs,hd⟩ := ha z hz
  obtain ⟨hs',hd'⟩ := hb z hz
  exact ⟨hs.sub hs',by rw [IntervalPrimitive.extDeriv_sub (hs.differentiableAt (by simp)) (hs'.differentiableAt (by simp)),hd,hd',sub_zero]⟩

theorem Regular.pull {a : ThreeForm PolarChart} (ha : Regular a) {f : PolarChart → PolarChart}
    (hf : ∀ z, CanonicalPolar.Valid z → ContDiffAt ℝ ∞ f z)
    (hv : ∀ z, CanonicalPolar.Valid z → CanonicalPolar.Valid (f z)) : Regular (TetrahedronIntegral.pull f a) := by
  intro z hz
  obtain ⟨hs,hd⟩ := ha _ (hv _ hz)
  exact ⟨Prism.smooth_pull (hf z hz) hs,closed_pull (hf z hz) hs hd⟩

theorem Regular.radial {a : ThreeForm PolarChart} (ha : Regular a) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hm : ∀ s, h s ∈ Icc 0 1) : Regular (TetrahedronIntegral.pull (polar h) a) :=
  ha.pull (fun _ _ ↦ (smooth_polar hh).contDiffAt) (fun _ hz ↦ ⟨⟨hm _,hz.1.2⟩,hz.2⟩)

theorem canonical_torus (T : CutTorus) : Regular (CanonicalPolar.canonical T.form) :=
  fun _ hz ↦ ⟨CutPolar.smooth_canonical_of ⟨T.smooth,T.closed⟩ hz,
    CutPolar.closed_canonical_of ⟨T.smooth,T.closed⟩ hz⟩

variable {T : CutTorus}

theorem regular (H : CutCap.Filling T) : Regular (CutPanels.form H) := by
  have hC : Regular (RelativeCutCap.form H) := fun _ hz ↦ RelativeCutCap.regular H hz
  have hT := canonical_torus T
  have hR : Regular (right H) := (hC.radial smooth_rightClock right_mem).pull
    (fun _ hz ↦ smooth_fiberPolar T hz.2.2) (fun _ ↦ valid_fiberPolar T)
  have h₀ : Regular (CutRim.trace 0 T.form) := fun _ hz ↦ CutRim.regular_trace ⟨T.smooth,T.closed⟩ (by simp) hz
  have h₁ : Regular (CutRim.trace 1 T.form) := fun _ hz ↦ CutRim.regular_trace ⟨T.smooth,T.closed⟩ (by simp) hz
  exact ((((hC.radial smooth_leftClock left_mem).add (hT.radial smooth_middleClock middle_mem)).add hR).sub h₀).sub h₁

theorem closed (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    extDeriv (interior (CutPanels.form H)) z = 0 := by
  obtain ⟨hs,h⟩ := regular H _ (CylinderExchange.coords_valid (z := (0,z)) hq hd)
  exact closed_pull (LocalPropagator.smooth_polarCoords hd) hs h

def Periodic (a : ThreeForm PolarChart) := ∀ z, a (z+CutCap.periodVector) = a z

theorem Periodic.radial {a : ThreeForm PolarChart} (ha : Periodic a) (h : ℝ → ℝ) :
    Periodic (pull (polar h) a) := by
  apply CutRim.pull_periodic (polar h) _ CutCap.periodVector _ _ ha
  intro z
  apply Prod.ext
  · change (h (z.1.1+0),z.1.2+1) = (h z.1.1+0,z.1.2+1)
    simp
  · rfl

theorem Periodic.fiber {a : ThreeForm PolarChart} (ha : Periodic a) (T : CutTorus) :
    Periodic (pull (fiberPolar T) a) := by
  apply CutRim.pull_periodic (fiberPolar T) _ CutCap.periodVector _ _ ha
  intro z
  have hD : divided T (z+CutCap.periodVector) = divided T z := by
    change PairCollision.secant (T.clutch (z.1.2+1)) (z.2.1+0) (z.2.2.1+0) (z.2.2.2+0) = _
    rw [T.periodic_clutch,add_zero,add_zero,add_zero]
    rfl
  refine Prod.ext ?_ ?_
  · rfl
  change (T.clutch (z.1.2+1) (z.2.1+0),(z.2.2.1+0)*‖divided T (z+CutCap.periodVector)‖,normalize (divided T (z+CutCap.periodVector))) =
    (T.clutch z.1.2 z.2.1+0,(z.2.2.1*‖divided T z‖)+0,normalize (divided T z)+0)
  simp only [hD,add_zero]
  rw [T.periodic_clutch z.1.2]

theorem periodic (H : CutCap.Filling T) : Periodic (CutPanels.form H) := by
  have hC : Periodic (RelativeCutCap.form H) := CutCapPeriod.periodic H
  have hp : Periodic T.form := by
    intro z
    change T.form ((z.1.1+0,z.1.2+1),z.2.1+0,z.2.2.1+0,z.2.2.2+0) = _
    simp only [add_zero]
    exact T.periodic_form _ _ _ _ _
  have hT : Periodic (CanonicalPolar.canonical T.form) :=
    CutRim.pull_periodic _ _ CutCap.periodVector (fun z ↦ by simp [CanonicalPolar.normalizePolar,CutCap.periodVector]) _ hp
  intro z
  change left H _ + middle T _ + right H _ - CutRim.trace 0 T.form _ - CutRim.trace 1 T.form _ = _
  rw [show left H (z+CutCap.periodVector) = left H z from hC.radial _ z,
    show middle T (z+CutCap.periodVector) = middle T z from hT.radial _ z,
    show right H (z+CutCap.periodVector) = right H z from ((hC.radial _).fiber T) z,
    CutRim.trace_periodic _ _ hp,CutRim.trace_periodic _ _ hp]
  rfl

/-- Equality on the interiors of all radial slices determines the complete
canonical value, including at a collision. -/
theorem canonical_agree {a b : ThreeForm PolarChart} {z : PolarChart} (hz : CanonicalPolar.Valid z)
    (ha : ContDiffAt ℝ ∞ (CanonicalPolar.canonical a) z) (hb : ContDiffAt ℝ ∞ (CanonicalPolar.canonical b) z)
    (he : ∀ w : PairChart, w.1 = z.1 → w.2.1 ≠ w.2.2 → interior a w = interior b w) :
    CanonicalPolar.canonical a z = CanonicalPolar.canonical b z := by
  have h (r : ℝ) (hr : 0 < r) : (CanonicalPolar.canonical a - CanonicalPolar.canonical b) (CanonicalPolar.radiusAt z r) = 0 := by
    rw [Pi.sub_apply,CanonicalPolar.canonical_eq_interior_pull _ (z := CanonicalPolar.radiusAt z r) hr hz.2.2,
      CanonicalPolar.canonical_eq_interior_pull _ (z := CanonicalPolar.radiusAt z r) hr hz.2.2]
    exact sub_eq_zero.mpr (pull_eq_of_value _ (he _ rfl (CanonicalPolar.realizedPair_distinct hr hz.2.2)))
  rcases hz.2.1.eq_or_lt with h₀ | h₀
  · have e : CanonicalPolar.radiusAt z 0 = z := (congrArg (CanonicalPolar.radiusAt z) h₀).trans rfl
    have hc : ContinuousAt (CanonicalPolar.canonical a-CanonicalPolar.canonical b) (CanonicalPolar.radiusAt z 0) := by
      rw [e]
      exact (ha.sub hb).continuousAt
    have hlim := CanonicalPolar.eq_at_zero_of_pos
      (f := fun r ↦ (CanonicalPolar.canonical a-CanonicalPolar.canonical b) (CanonicalPolar.radiusAt z r))
      (hc.comp (f := CanonicalPolar.radiusAt z) (by unfold CanonicalPolar.radiusAt; fun_prop)) h
    exact sub_eq_zero.mp (by simpa only [e,Pi.sub_apply] using hlim)
  · exact sub_eq_zero.mp (h _ h₀)

theorem canonical_regular {a : ThreeForm PolarChart} (ha : Regular a) {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    ContDiffAt ℝ ∞ (CanonicalPolar.canonical a) z :=
  Prism.smooth_pull (CanonicalPolar.smooth_normalizePolar hz.2.2) (ha (CanonicalPolar.normalizePolar z) ⟨hz.1,hz.2.1,(normalize_eq_zero_iff _).not.mpr hz.2.2⟩).1

theorem collision_agree {a b : ThreeForm PolarChart} (ha : Regular a) (hb : Regular b)
    {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0)
    (he : ∀ w : PairChart, w.1 = z.1 → w.2.1 ≠ w.2.2 → interior a w = interior b w) :
    pull FamilyCollision.normalizedCollision a z = pull FamilyCollision.normalizedCollision b z := by
  have hv : CanonicalPolar.Valid (CanonicalPolar.collision z) := ⟨hq,le_rfl,hu⟩
  have h := pull_eq_of_value CanonicalPolar.collision (x := z)
    (canonical_agree hv (canonical_regular ha hv) (canonical_regular hb hv) he)
  unfold CanonicalPolar.canonical at h
  rw [AngularPullback.pull_comp _ (CanonicalPolar.smooth_collision.differentiable (by simp) z)
    ((CanonicalPolar.smooth_normalizePolar (z := CanonicalPolar.collision z) hu).differentiableAt (by simp)),
    AngularPullback.pull_comp _ (CanonicalPolar.smooth_collision.differentiable (by simp) z)
    ((CanonicalPolar.smooth_normalizePolar (z := CanonicalPolar.collision z) hu).differentiableAt (by simp))] at h
  exact h

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelRegularity
