-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/FoldDirections.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/FoldDirections.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/FoldDirections.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.FoldCoordinates
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SheetDirections

/-! Transverse frames at an embedded pair of triangular wings. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Matrix Module
open scoped Matrix

noncomputable section

/-- A coplanar second triangle is on the opposite side of its common edge
when the two open wings do not meet. Its positive oriented normal is then
a positive multiple of that of the first triangle. -/
theorem consistently_oriented_flat_fold (e w v : Triple) (first : e ⨯₃ w ≠ 0)
    (second : v ⨯₃ e ≠ 0) (separate : ¬ ∃ k t : ℝ, 0 < t ∧ v = k • e + t • w)
    (flat : v ⬝ᵥ (e ⨯₃ w) = 0) : ∃ c : ℝ, 0 < c ∧ v ⨯₃ e = c • (e ⨯₃ w) := by
  let n := e ⨯₃ w
  have nonzero : n ⬝ᵥ n ≠ 0 := mt dotProduct_self_eq_zero.mp first
  have detgen : e ⬝ᵥ (w ⨯₃ n) = n ⬝ᵥ n :=
    (triple_product_permutation e w n).trans (triple_product_permutation w n e)
  have ind : LinearIndependent ℝ ![e,w,n] :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := ![e,w,n])
      ((triple_product_eq_det e w n) ▸ detgen ▸ nonzero)
  let basis := basisOfLinearIndependentOfCardEqFinrank ind (by simp [Triple])
  have hb : ⇑basis = ![e,w,n] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let z := foldFrame basis v
  have coord : v = z.1.1 • e + z.1.2 • w + z.2 • n := by
    have eq := foldFrame_inverse basis z
    rw [hb] at eq
    simpa [z,Matrix.cons_val] using eq
  have zero : z.2 = 0 := by
    have eq := congrArg (· ⬝ᵥ n) coord
    simp only [add_dotProduct,smul_dotProduct,show e ⬝ᵥ n = 0 from dot_self_cross _ _,
      show w ⬝ᵥ n = 0 from dot_cross_self _ _,smul_eq_mul,mul_zero,zero_add] at eq
    exact (mul_eq_zero.mp (eq.symm.trans flat)).resolve_right nonzero
  rw [zero,zero_smul,add_zero] at coord
  have normal : v ⨯₃ e = (-z.1.2) • n := by
    calc
      v ⨯₃ e = (z.1.1 • e + z.1.2 • w) ⨯₃ e := congrArg (· ⨯₃ e) coord
      _ = (-z.1.2) • n := by
        rw [LinearMap.map_add₂,LinearMap.map_smul₂,LinearMap.map_smul₂,cross_self,smul_zero,zero_add,
          ← cross_anticomm e w,smul_neg,neg_smul]
  have tne : z.1.2 ≠ 0 := fun eq => second (by rw [normal,eq,neg_zero,zero_smul])
  have less : z.1.2 < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => separate ⟨_,_,h,coord⟩)) tne
  exact ⟨_,neg_pos.mpr less,normal⟩

/-- The axes are obtained on the actual crease for the folded sheet,
and in the transverse plane for the flat sheet. -/
theorem directions_of_separated_wings (e w v m : Triple) (transverse : e ⬝ᵥ m ≠ 0)
    (first : e ⨯₃ w ≠ 0) (second : v ⨯₃ e ≠ 0)
    (separate : ¬ ∃ k t : ℝ, 0 < t ∧ v = k • e + t • w) :
    ∃ (s : ℝ) (b : Triple), s ≠ 0 ∧ SheetDirections (e ⨯₃ w) m (s • e) b ∧
      SheetDirections (v ⨯₃ e) m (s • e) b :=
  SheetDirections.at_fold e w v m transverse first
    (consistently_oriented_flat_fold e w v first second separate)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
