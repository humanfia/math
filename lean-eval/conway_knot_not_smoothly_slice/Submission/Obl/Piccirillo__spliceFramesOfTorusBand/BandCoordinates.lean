-- Integer comparison adapted from LOT tree conway_knot_not_smoothly_slice, o133/x0410 at 60e0e63,
-- Submission/Obl/Piccirillo__untwistedBandToConway/Endpoints.lean.
import Submission.Lib.ConwayTorusBandChecks
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandCoordinates

open Submission.Lib.KirbyBands

/-- Identify a reduced rational point with the stored integer homogeneous
coordinates by cross-multiplication in each coordinate. -/
def coordinateAgreement (v : Vertex) (p : Point) : Prop :=
  v.x * (p 0).den = (p 0).num * v.den ∧
  v.y * (p 1).den = (p 1).num * v.den ∧
  v.z * (p 2).den = (p 2).num * v.den

private theorem rat_eq {n : ℤ} {d : ℤ} {q : ℚ} (hd : d ≠ 0)
    (h : n * (q.den : ℤ) = q.num * d) : (n : ℚ) / d = q := by
  conv_rhs => rw [← Rat.num_div_den q]
  apply (div_eq_div_iff (by exact_mod_cast hd) (by exact_mod_cast q.den_nz)).mpr
  exact_mod_cast h

private theorem of_matches {v : Vertex} {p : Point} (h : coordinateAgreement v p) : v.point = p := by
  obtain ⟨hx,hy,hz⟩ := h
  have pos : v.den ≠ 0 := ne_of_gt v.den_pos
  funext k
  fin_cases k
  · exact rat_eq pos hx
  · exact rat_eq pos hy
  · exact rat_eq pos hz

theorem from_homogeneous {xs : List Vertex} {ps : Loop}
    (h : List.Forall₂ coordinateAgreement xs ps) : xs.map Vertex.point = ps := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, of_matches h, ih]

/-- Check the cuts in the torus chart and compare the coordinates as integers. -/
theorem knot_eq_of_agreement {n : ℤ} {xs : List Vertex}
    (h : List.Forall₂ coordinateAgreement xs (Submission.Lib.ConwayTorusBandChecks.knot n)) :
    Submission.Lib.ConwayTorusBand.knot n = xs.map Vertex.point :=
  (Submission.Lib.ConwayTorusBandChecks.library_knot n).trans (from_homogeneous h).symm

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandCoordinates
