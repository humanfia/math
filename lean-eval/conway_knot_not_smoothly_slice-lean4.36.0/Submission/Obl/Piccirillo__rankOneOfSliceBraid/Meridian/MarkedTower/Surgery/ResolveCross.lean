-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ResolveCross.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ResolveCross.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ResolveCross.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

/-! Local piecewise affine resolutions along a polygonal double curve. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function
open Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

/-- Cut off the vertex of the two positive coordinate rays at total
coordinate `r`. The parameter runs along the difference of the coordinates. -/
def cornerArc (r t : ℝ) : ℝ × ℝ :=
  ((max r |t| + t) / 2, (max r |t| - t) / 2)

theorem corner_sum (r t : ℝ) : (cornerArc r t).1 + (cornerArc r t).2 = max r |t| := by
  unfold cornerArc
  dsimp
  ring

theorem corner_difference (r t : ℝ) : (cornerArc r t).1 - (cornerArc r t).2 = t := by
  unfold cornerArc
  dsimp
  ring

theorem corner_positive_ray {r t : ℝ} (pos : 0 ≤ t) (far : r ≤ t) : cornerArc r t = (t, 0) := by
  simp [cornerArc, abs_of_nonneg pos, max_eq_right far]

theorem corner_negative_ray {r t : ℝ} (neg : t ≤ 0) (far : r ≤ -t) : cornerArc r t = (0, -t) := by
  simp [cornerArc, abs_of_nonpos neg, max_eq_right far]
  ring

theorem continuous_cornerArc : Continuous (fun rt : ℝ × ℝ => cornerArc rt.1 rt.2) := by
  unfold cornerArc
  fun_prop

theorem corner_formulas : Formulas (fun rt : ℝ × ℝ => cornerArc rt.1 rt.2) := by
  have radius : Formulas (fun rt : ℝ × ℝ => max rt.1 |rt.2|) :=
    Formulas.id.fst.max Formulas.id.snd.abs
  simpa only [cornerArc, id_eq, smul_eq_mul, div_eq_inv_mul] using
    ((radius.add Formulas.id.snd).smul (2:ℝ)⁻¹).pair ((radius.sub Formulas.id.snd).smul (2:ℝ)⁻¹)

/-- Simultaneously connect one pair of adjacent rays in the positive
quadrant and the opposite pair in the negative quadrant. -/
def crossingBranch (r : ℝ) (side : Bool) (t : ℝ) : ℝ × ℝ :=
  if side then cornerArc r t else -cornerArc r t

theorem branch_injective {r : ℝ} (pos : 0 < r) :
    Injective (fun p : Bool × ℝ => crossingBranch r p.1 p.2) := by
  rintro ⟨s,x⟩ ⟨k,y⟩ eq
  have sums := congrArg (fun z : ℝ × ℝ => z.1 + z.2) eq
  have inj : Injective (cornerArc r) := by
    intro a b e
    simpa only [corner_difference] using congrArg (fun z : ℝ × ℝ => z.1 - z.2) e
  cases s <;> cases k
  · exact Prod.ext rfl (inj (neg_injective eq))
  · change -(cornerArc r x).1 + -(cornerArc r x).2 = (cornerArc r y).1 + (cornerArc r y).2 at sums
    rw [← neg_add, corner_sum, corner_sum] at sums
    linarith [le_max_left r |x|, le_max_left r |y|]
  · change (cornerArc r x).1 + (cornerArc r x).2 = -(cornerArc r y).1 + -(cornerArc r y).2 at sums
    rw [← neg_add, corner_sum, corner_sum] at sums
    linarith [le_max_left r |x|, le_max_left r |y|]
  · exact Prod.ext rfl (inj eq)

theorem crossingBranch_formulas (side : Bool) :
    Formulas (fun rt : ℝ × ℝ => crossingBranch rt.1 side rt.2) := by
  cases side
  · simpa [crossingBranch] using (Formulas.const (0 : ℝ × ℝ)).sub corner_formulas
  · exact corner_formulas

/-- Outside the part of the marked tube being resolved, the two replacement
annuli use the original parametrized rays. -/
theorem branch_fixed {r t : ℝ} (far : r ≤ |t|) (side : Bool) :
    crossingBranch r side t = crossingBranch 0 side t := by
  simp only [crossingBranch, cornerArc, max_eq_right far, max_eq_right (abs_nonneg t)]

/-- In a product chart around the circle the two replacement annuli are
disjoint embedded strips, including fibres where the allowed width varies. -/
theorem crossing_tube_injective {C Y : Type*} (chart : C × (ℝ × ℝ) → Y)
    (inj : Injective chart) (radius : C → ℝ) (pos : ∀ c, 0 < radius c) :
    Injective (fun p : C × (Bool × ℝ) =>
        chart (p.1, crossingBranch (radius p.1) p.2.1 p.2.2)) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  obtain ⟨rfl,h'⟩ := Prod.mk.inj (inj h)
  exact Prod.ext rfl (branch_injective (pos a) h')

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
