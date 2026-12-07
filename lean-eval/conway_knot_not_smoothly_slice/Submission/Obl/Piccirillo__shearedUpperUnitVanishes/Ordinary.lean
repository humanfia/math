-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Ordinary.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Correction

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Lib BraidLee Matrix
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain (diagram)
open scoped Classical
noncomputable section
local instance {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

abbrev TopBidegree (b : KnotBraid) (h : ℤ) (a : Enhancement b) : Prop :=
  homDegree a = h ∧ quantumDegree a = topDegree b

/-- The ordinary differential in the quantum grading of the all-unit tensor,
extended by zero outside its source and target. -/
def topBlock (b : KnotBraid) (h : ℤ) : Matrix (Enhancement b) (Enhancement b) ℚ :=
  fun z a => if TopBidegree b h a ∧ TopBidegree b (h+1) z then coefficient a z else 0

private theorem functional_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℚ) →ₗ[ℚ] ℚ) (x : I → ℚ) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℚ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [hx, map_sum]
  simp

/-- If every ordinary cycle in the all-unit quantum grading has zero unit
coordinate, the required rational correcting functional exists. -/
theorem rank_of_unit_vanishes (b : KnotBraid)
    (hv : ∀ x : Enhancement b → ℚ, (topBlock b 0).mulVec x = 0 → x (allUnit b) = 0) :
    0 < LeeMovieRank.rank (diagram b) true (4 - topDegree b) := by
  let A := topBlock b 0
  let E : (Enhancement b → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (allUnit b)
  have he : E ∈ A.mulVecLin.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact hv
  obtain ⟨g,hg⟩ := he
  refine rank_of_unit_correction b
    (fun z => if TopBidegree b 1 z then g (Pi.single z 1) else 0) ?_ ?_
  · intro z hz
    exact of_not_not (fun h => hz (ite_eq_right h))
  · intro a h₀ hq
    have ha : TopBidegree b 0 a := ⟨h₀,hq⟩
    have h := DFunLike.congr_fun hg (Pi.single a 1)
    change g (A.mulVec (Pi.single a 1)) = (Pi.single a 1 : Enhancement b → ℚ) (allUnit b) at h
    rw [Matrix.mulVec_single_one, functional_coordinates, Pi.single_apply] at h
    delta Matrix.col at h
    simpa only [A,Matrix.transpose_apply,topBlock,TopBidegree,h₀,hq,and_self,true_and,zero_add,ite_mul,mul_ite,zero_mul,mul_zero,
      eq_comm (a := allUnit b) (b := a)] using h

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
