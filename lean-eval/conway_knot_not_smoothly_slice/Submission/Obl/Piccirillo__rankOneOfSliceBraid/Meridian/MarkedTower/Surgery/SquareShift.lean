-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/SquareShift.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/SquareShift.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/SquareShift.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.CycleResolution
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeFibers

/-! A compactly supported PL change on each side of the resolved seam. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function
open Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

def radial (u : ℝ × ℝ) : ℝ := max |u.1| |u.2|

def bevel (r : ℝ) (u : ℝ × ℝ) : ℝ := max 0 (r-radial u)/2

/-- On the two appropriate coordinate rays this moves the original
corner to the chosen bevel. On the entire outside of a smaller square
the map is the identity. -/
def shiftCorner (r : ℝ) (s : Bool) (u : ℝ × ℝ) : ℝ × ℝ :=
  if s then u + (bevel r u,bevel r u) else u - (bevel r u,bevel r u)

theorem continuous_shiftCorner (r : ℝ) (s : Bool) : Continuous (shiftCorner r s) := by
  have h : Continuous (fun u : ℝ × ℝ => max (0:ℝ) (r-max |u.1| |u.2|)/2) := by fun_prop
  cases s
  · exact continuous_id.sub (h.prodMk h)
  · exact continuous_id.add (h.prodMk h)

theorem formulas_shiftCorner (r : ℝ) (s : Bool) : Formulas (shiftCorner r s) := by
  have rad : Formulas radial := Formulas.id.fst.abs.max Formulas.id.snd.abs
  have b : Formulas (bevel r) := by
    change Formulas (fun u : ℝ × ℝ => max 0 (r-radial u)/2)
    simpa only [div_eq_inv_mul,smul_eq_mul] using
      ((Formulas.const (0:ℝ)).max ((Formulas.const r).sub rad)).smul ((2:ℝ)⁻¹)
  cases s
  · exact Formulas.id.sub (b.pair b)
  · exact Formulas.id.add (b.pair b)

theorem shift_fixed {r : ℝ} (s : Bool) {u : ℝ × ℝ} (outside : r ≤ radial u) : shiftCorner r s u = u := by
  have b : bevel r u = 0 := by simp [bevel,max_eq_left (sub_nonpos.mpr outside)]
  cases s <;> simp [shiftCorner,b]

theorem shift_maps_square {ε r : ℝ} (small : r ≤ ε) (s : Bool) :
    MapsTo (shiftCorner r s) (SpatialPrism.square ε) (SpatialPrism.square ε) := by
  intro u hu
  have bounds : radial u ≤ ε := max_le (abs_le.mpr hu.1) (abs_le.mpr hu.2)
  have plus : 0 ≤ bevel r u := by unfold bevel; positivity
  have total : radial u + bevel r u ≤ ε := by
    unfold bevel
    rcases le_total (r-radial u) 0 with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h]
      linarith
  have coord (x : ℝ) (bound : |x| ≤ radial u) :
      (-ε ≤ x + bevel r u ∧ x + bevel r u ≤ ε) ∧ (-ε ≤ x - bevel r u ∧ x - bevel r u ≤ ε) := by
    obtain ⟨lo,hi⟩ := abs_le.mp bound
    constructor <;> constructor <;> linarith
  have cx := coord _ (le_max_left |u.1| |u.2|)
  have cy := coord _ (le_max_right |u.1| |u.2|)
  cases s
  · exact ⟨cx.2,cy.2⟩
  · exact ⟨cx.1,cy.1⟩

/-- On either signed pair of adjacent rays the shift has precisely the
embedded annulus parametrization previously constructed. -/
theorem shift_on_rays (r : ℝ) (s : Bool) (t : ℝ) :
    shiftCorner r s (crossingBranch 0 s t) = crossingBranch r s t := by
  have bare : radial (cornerArc 0 t) = |t| := by
    rcases le_total 0 t with hp | hn
    · rw [corner_positive_ray hp hp]
      simp [radial]
    · rw [corner_negative_ray hn (neg_nonneg.mpr hn)]
      simp [radial]
  have negRad (u : ℝ × ℝ) : radial (-u) = radial u := by simp [radial]
  have displacement : bevel r (cornerArc 0 t) = (max r |t| - |t|)/2 := by
    rw [bevel,bare]
    rcases le_total r |t| with h | h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right h,sub_self]
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left h]
  have plus : cornerArc 0 t + (bevel r (cornerArc 0 t),bevel r (cornerArc 0 t)) = cornerArc r t := by
    rw [displacement]
    ext <;> simp only [cornerArc,max_eq_right (abs_nonneg t),Prod.fst_add,Prod.snd_add] <;> ring
  cases s
  · change -cornerArc 0 t - (bevel r (-cornerArc 0 t),bevel r (-cornerArc 0 t)) = -cornerArc r t
    have b : bevel r (-cornerArc 0 t) = bevel r (cornerArc 0 t) := by rw [bevel,negRad]; rfl
    rw [b,← neg_add',plus]
  · exact plus

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
