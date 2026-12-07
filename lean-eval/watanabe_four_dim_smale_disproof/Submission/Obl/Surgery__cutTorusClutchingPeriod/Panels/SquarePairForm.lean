import Submission.Lib.TetrahedronIntegral

/- Adapted from this LOT tree, o003, x0014 at 4080155, SquarePairForm.lean. -/

/-! # Smooth symmetric pair forms with prescribed exterior positions on a square -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Lib.TetrahedronIntegral
open Set
open scoped ContDiff

noncomputable section

structure SquareCoordinates where
  position : Base × E → E
  smooth : ContDiff ℝ ∞ position
  outside : ∀ b ∈ square, ∀ y : E, 1 < ‖y‖ → position (b,y) = y

namespace SquareCoordinates

def point (V : SquareCoordinates) (b : Base) (y : E) : E := V.position (b,y)

def chord (V : SquareCoordinates) (z : PairChart) : E := V.point z.1 z.2.2 - V.point z.1 z.2.1

theorem smooth_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (V : SquareCoordinates)
    {b : X → Base} {y : X → E} (hb : ContDiff ℝ ∞ b) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun x ↦ V.point (b x) (y x)) := V.smooth.comp (hb.prodMk hy)

theorem smooth_chord (V : SquareCoordinates) : ContDiff ℝ ∞ V.chord :=
  (V.smooth_point contDiff_fst (contDiff_snd.comp contDiff_snd)).sub
    (V.smooth_point contDiff_fst (contDiff_fst.comp contDiff_snd))

def standard : SquareCoordinates := ⟨Prod.snd,contDiff_snd,fun _ _ _ _ ↦ rfl⟩

def ofLoop (p : SmoothLoop) : SquareCoordinates where
  position z := z.2 + z.1.1 • (p.motion (z.1.2,z.2) - z.2)
  smooth := contDiff_snd.add ((contDiff_fst.comp contDiff_fst).smul
    ((p.smooth_motion.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))
  outside b hb y hy := by
    obtain ⟨r,hr,he⟩ := p.collar
    simp only [(he b hb y (hr.trans hy)).1,sub_self,smul_zero,add_zero]

end SquareCoordinates

/-- These hypotheses control absolute convergence of the six-edge product up to
finite collisions and infinity. No side trace is needed for convergence. -/
structure SquarePairForm where
  coordinates : SquareCoordinates
  form : ThreeForm PolarChart
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ form z
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior form) z = interior form z
  exterior : ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ → interior form z = pull coordinates.chord Submission.Lib.DiskAngular.normalizedAngular z

def SquarePairForm.ofPropagator {p : SmoothLoop} (w : Propagator p) : SquarePairForm :=
  ⟨.ofLoop p,w.form,w.smooth,w.symmetric,w.exterior⟩

scoped instance {p : SmoothLoop} : CoeOut (Propagator p) SquarePairForm := ⟨SquarePairForm.ofPropagator⟩

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
