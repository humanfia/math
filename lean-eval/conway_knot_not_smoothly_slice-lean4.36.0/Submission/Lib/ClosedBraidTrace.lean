-- Adapted from: here:o098
import Submission.Lib.DiskMeridians

/-! Spatial pages and oriented lifts of a loop of unordered configurations. -/

namespace Submission.Lib.ClosedBraidTrace

open LeanEval.KnotTheory DiskMeridians Set

variable {n : ℕ} {K : Conf n}

/-- The point with complex fiber coordinate z over positive angle t in turns. -/
noncomputable def point (t : ℝ) (z : ℂ) : R3 :=
  let u := RibbonBoundary.unitCircle t
  BraidClosure.mkR3 ((2 + z.re) * u.1) ((2 + z.re) * u.2) z.im

/-- The spatial point set of one page in the zero-framed round torus. -/
noncomputable def page (p : Path K K) (t : unitInterval) : Set R3 :=
  point t '' ((p t).val : Set ℂ)

def InDisk (p : Path K K) : Prop :=
  ∀ (t : unitInterval) (z : ℂ), z ∈ ((p t).val : Set ℂ) → ‖z‖ < 1

/-- Follow a single sheet in increasing base angle through its first return. -/
structure Strand (p : Path K K) where
  track : C(ℝ, R3)
  onPage : ∀ (t : unitInterval) (k : ℤ), track ((t : ℝ) + k) ∈ page p t
  turns : ℕ
  positive : 0 < turns
  periodic : Function.Periodic track (turns : ℝ)
  firstReturn : ∀ j : ℕ, 0 < j → j < turns → track (j : ℝ) ≠ track 0

/-- Traverse the primitive component in unit time, starting at the marked sheet. -/
noncomputable def component (p : Path K K) (s : Strand p) (t : ℝ) : R3 :=
  s.track ((s.turns : ℝ) * t)

/-- Positive angle, in turns, along the first side of the square with corners on the axes. -/
noncomputable def sideAngle (s : ℝ) : ℝ :=
  (Real.pi / 4 + Real.arctan (2 * s - 1)) / (2 * Real.pi)

/-- Fiber coordinate after aligning the rectangle's radial pages. The real part
is the radial displacement and the imaginary part is the rescaled strand position. -/
noncomputable def sideFiber (c s : ℝ) (z : ℂ) : ℂ :=
  let ρ := Real.sqrt 2 * Real.sqrt (1 + (2 * s - 1)^2)
  ⟨ρ * (1 - z.im / 50) - 2, c * z.re⟩

/-- Position and height in a crossing slab, sampled at a common depth. -/
noncomputable def slab (g : ℤ) (u : ℝ) (p : ℕ) : ℂ :=
  let raised := p = (if 0 < g then g.natAbs else g.natAbs + 1)
  let a := if raised then max 0 (min 1 (2 * u - 1/2)) else u
  ⟨(1-a)*p + a * BraidLee.endPos [g] p, if raised then min 1 (4 * min u (1-u)) else 0⟩

/-- On the descending side the fibers read the signed slabs. The other three
sides have the constant row in rectangle coordinates. For the empty word all
four sides carry that row. The angular endpoints are included on both sides. -/
def HasPolygonPages (w : List ℤ) (c : ℝ) (p : Path K K) : Prop :=
  (∀ (j : Fin w.length) (u t : unitInterval),
    let s := ((j.val : ℝ) + u) / w.length
    (t : ℝ) = sideAngle s →
      ((p t).val : Set ℂ) =
        range (fun i : Fin n => sideFiber c s (slab w[j] u (i.val+1)))) ∧
  (∀ (j : Fin 4), j.val ≠ 0 ∨ w = [] → ∀ u t : unitInterval,
    (t : ℝ) = (j.val : ℝ)/4 + sideAngle u →
      ((p t).val : Set ℂ) = range (fun i : Fin n => sideFiber c u (DiskMeridians.standardPoint i)))

end Submission.Lib.ClosedBraidTrace
