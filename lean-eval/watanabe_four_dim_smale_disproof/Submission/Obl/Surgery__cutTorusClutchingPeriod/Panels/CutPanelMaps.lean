import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RelativeCutCap

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, CutPanelMaps.lean. -/

/-! # Radial reparametrization and the clutch map on polar pairs -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold

noncomputable section

def base (h : ℝ → ℝ) (q : Base) : Base := (h q.1,q.2)
def polar (h : ℝ → ℝ) (z : PolarChart) : PolarChart := (base h z.1,z.2)
def pair (h : ℝ → ℝ) (z : PairChart) : PairChart := (base h z.1,z.2)
def fiberPair (T : CutTorus) (z : PairChart) : PairChart := (z.1,T.clutch z.1.2 z.2.1,T.clutch z.1.2 z.2.2)

theorem smooth_base {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (base h) :=
  (hh.comp contDiff_fst).prodMk contDiff_snd
theorem smooth_polar {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (polar h) :=
  ((smooth_base hh).comp contDiff_fst).prodMk contDiff_snd
theorem smooth_pair {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (pair h) :=
  ((smooth_base hh).comp contDiff_fst).prodMk contDiff_snd
theorem smooth_fiberPair (T : CutTorus) : ContDiff ℝ ∞ (fiberPair T) :=
  contDiff_fst.prodMk ((T.smooth_clutch.comp (f := fun z : PairChart ↦ (z.1.2,z.2.1)) (by fun_prop)).prodMk
    (T.smooth_clutch.comp (f := fun z : PairChart ↦ (z.1.2,z.2.2)) (by fun_prop)))

theorem interior_radial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ThreeForm PolarChart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (pull (polar h) a) z = pull (pair h) (interior a) z :=
  CylinderExchange.pull_commute a rfl (LocalPropagator.smooth_polarCoords hd) (smooth_polar hh).contDiffAt
    (smooth_pair hh).contDiffAt (LocalPropagator.smooth_polarCoords hd)

theorem collision_radial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ThreeForm PolarChart) {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull FamilyCollision.normalizedCollision (pull (polar h) a) z =
      pull (pair h) (pull FamilyCollision.normalizedCollision a) z :=
  CylinderExchange.pull_commute a rfl (FamilyCollision.smooth_normalizedCollision hu) (smooth_polar hh).contDiffAt
    (smooth_pair hh).contDiffAt (FamilyCollision.smooth_normalizedCollision hu)

def divided (T : CutTorus) (z : PolarChart) : E :=
  PairCollision.secant (T.clutch z.1.2) z.2.1 z.2.2.1 z.2.2.2

def fiberPolar (T : CutTorus) (z : PolarChart) : PolarChart :=
  (z.1,T.clutch z.1.2 z.2.1,z.2.2.1 * ‖divided T z‖,normalize (divided T z))

theorem divided_ne (T : CutTorus) {z : PolarChart} (hu : z.2.2.2 ≠ 0) : divided T z ≠ 0 :=
  PairCollision.secant_ne_zero _ _ _ hu

theorem smooth_fiberPolar (T : CutTorus) {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (fiberPolar T) z := by
  let j (v : PolarChart) := (v.1.2,v.2)
  have hj : ContDiff ℝ ∞ j := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  exact contDiffAt_fst.prodMk ((PairCollision.contDiffAt_lift_coordinates T.clutch T.smooth_clutch (j z) hu).comp z hj.contDiffAt)

theorem valid_fiberPolar (T : CutTorus) {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    CanonicalPolar.Valid (fiberPolar T z) :=
  ⟨hz.1,mul_nonneg hz.2.1 (norm_nonneg _),(normalize_eq_zero_iff _).not.mpr (divided_ne T hz.2.2)⟩

theorem fiber_coordinates (T : CutTorus) :
    fiberPolar T ∘ LocalPropagator.polarCoords = LocalPropagator.polarCoords ∘ fiberPair T := by
  funext z
  let c := divided T (LocalPropagator.polarCoords z)
  have hc : ‖z.2.2-z.2.1‖ • c = T.clutch z.1.2 z.2.2 - T.clutch z.1.2 z.2.1 := by
    have h := PairCollision.smul_secant (f := (T.clutch z.1.2 : E → E))
      ((T.smooth_clutch.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
      z.2.1 ‖z.2.2-z.2.1‖ (normalize (z.2.2-z.2.1))
    simpa only [c,divided,LocalPropagator.polarCoords,norm_smul_normalize,add_sub_cancel] using h
  have hr : ‖z.2.2-z.2.1‖ * ‖c‖ = ‖T.clutch z.1.2 z.2.2 - T.clutch z.1.2 z.2.1‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using congrArg norm hc
  have hu : normalize c = normalize (T.clutch z.1.2 z.2.2 - T.clutch z.1.2 z.2.1) := by
    by_cases hd : z.2.2 = z.2.1
    · have h₀ : c = 0 := by simp [c,divided,LocalPropagator.polarCoords,hd,PairCollision.secant_zero]
      simp [h₀,hd]
    · rw [← hc,normalize_smul_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd))]
  exact congrArg (fun d : ℝ × E ↦ (z.1,T.clutch z.1.2 z.2.1,d)) (Prod.ext hr hu)

theorem interior_fiber (T : CutTorus) (a : ThreeForm PolarChart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (pull (fiberPolar T) a) z = pull (fiberPair T) (interior a) z :=
  CylinderExchange.pull_commute a (fiber_coordinates T) (LocalPropagator.smooth_polarCoords hd)
    (smooth_fiberPolar T ((normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)))
    (smooth_fiberPair T).contDiffAt (LocalPropagator.smooth_polarCoords ((T.clutch z.1.2).injective.ne hd))

def spatial (T : CutTorus) (z : ℝ × E) := fderiv ℝ (T.clutch z.1) z.2

theorem smooth_spatial (T : CutTorus) : ContDiff ℝ ∞ (spatial T) := by
  apply ContDiff.fderiv (f := fun z : ℝ × E ↦ fun x ↦ T.clutch z.1 x) (m := ∞)
  · exact T.smooth_clutch.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × E) × E ↦ (z.1.1,z.2)))
  · exact contDiff_snd
  · simp

def tangent (T : CutTorus) (z : PairChart) : PairChart :=
  (z.1,T.clutch z.1.2 z.2.1,spatial T (z.1.2,z.2.1) z.2.2)

theorem smooth_tangent (T : CutTorus) : ContDiff ℝ ∞ (tangent T) := by
  have hj : ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1.2,z.2.1)) := by fun_prop
  exact contDiff_fst.prodMk ((T.smooth_clutch.comp hj).prodMk (((smooth_spatial T).comp hj).clm_apply (by fun_prop)))

theorem tangent_ne (T : CutTorus) {z : PairChart} (hu : z.2.2 ≠ 0) : (tangent T z).2.2 ≠ 0 := by
  simpa only [tangent,spatial,PairCollision.secant_zero] using
    PairCollision.secant_ne_zero (T.clutch z.1.2) z.2.1 0 hu

theorem fiber_collision (T : CutTorus) (a : ThreeForm PolarChart) {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull FamilyCollision.normalizedCollision (pull (fiberPolar T) a) z =
      pull (tangent T) (pull FamilyCollision.normalizedCollision a) z := by
  have he : fiberPolar T ∘ FamilyCollision.normalizedCollision = FamilyCollision.normalizedCollision ∘ tangent T := by
    funext w
    simp [fiberPolar,FamilyCollision.normalizedCollision,divided,tangent,spatial,PairCollision.secant_zero,
      LocalPropagator.normalize_apply_normalize]
  exact CylinderExchange.pull_commute a he (FamilyCollision.smooth_normalizedCollision hu)
    (smooth_fiberPolar T ((normalize_eq_zero_iff _).not.mpr hu)) (smooth_tangent T).contDiffAt
    (FamilyCollision.smooth_normalizedCollision (tangent_ne T hu))

/-- Pull the torus seam identity back to the strip with its unused radial coordinate. -/
theorem seam (T : CutTorus) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull (CutRim.pairAt 1) (interior T.form) z = pull (fiberPair T) (pull (CutRim.pairAt 0) (interior T.form)) z := by
  let j (w : PairChart) := (w.1.2,w.2)
  let L (v : ℝ × (E × E)) : PairChart := ((1,v.1),v.2)
  let R (v : ℝ × (E × E)) : PairChart := ((0,v.1),T.clutch v.1 v.2.1,T.clutch v.1 v.2.2)
  have hj : ContDiff ℝ ∞ j := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have hR : ContDiff ℝ ∞ R := (contDiff_const.prodMk contDiff_fst).prodMk
    ((T.smooth_clutch.comp (f := fun v : ℝ × E × E ↦ (v.1,v.2.1)) (by fun_prop)).prodMk
      (T.smooth_clutch.comp (f := fun v : ℝ × E × E ↦ (v.1,v.2.2)) (by fun_prop)))
  have h := pull_eq_of_value j (x := z) (show pull L (interior T.form) (j z) = pull R (interior T.form) (j z) from T.seam _ hd)
  rw [AngularPullback.pull_comp _ (hj.differentiable (by simp) _) (hL.differentiable (by simp) _),
    AngularPullback.pull_comp _ (hj.differentiable (by simp) _) (hR.differentiable (by simp) _)] at h
  rw [AngularPullback.pull_comp _ ((smooth_fiberPair T).differentiable (by simp) _) ((CutRim.smooth_pairAt 0).differentiable (by simp) _)]
  exact h

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
