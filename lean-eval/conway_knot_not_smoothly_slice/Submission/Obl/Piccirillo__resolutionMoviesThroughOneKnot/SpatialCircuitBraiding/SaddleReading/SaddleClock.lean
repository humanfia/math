-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddleClock.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/SaddleClock.lean.
-- From this LOT tree, o011/x0019, SaddleClock.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleTransfer

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites

open Function Set Submission.Lib.DiskMeridians
open Submission.Lib.ClosedBraidTrace Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (linkIsotopic_of_marked_loops)
open Submission.Obl.Piccirillo__wordOfGeometricBraid (square_sides sorted_admissible access)
open Path.Homotopic.Quotient
open scoped unitInterval
noncomputable section

/-- An arbitrary configuration admits a marking path from the standard row. -/
def standardTail {n : ℕ} (K : Conf n) : Path (standardConf n) K := by
  let e := K.property.some
  let v (i : Fin n) := (e i).val
  have inj : Injective v := Subtype.val_injective.comp e.injective
  let π := (sorted_admissible v inj).choose
  apply access (v ∘ π) (sorted_admissible v inj).choose_spec
  rw [π.surjective.range_comp]
  exact Subset.antisymm (range_subset_iff.mpr fun i => (e i).property)
    (fun z hz => ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩)

/-- The actual loop read in uniform angular time, with its usual seam at zero. -/
def periodicLoop {X : Type*} [TopologicalSpace X] (F : C(ℝ,X)) (per : Periodic F 1) :
    Path (F 0) (F 0) where
  toFun t := F (t : ℝ)
  continuous_toFun := F.continuous.comp continuous_subtype_val
  source' := rfl
  target' := by simpa using per 0

private theorem remark {X : Type*} [TopologicalSpace X] {o x y : X}
    (tail : Path o y) (p : Path x x) (q : Path y y) (u : Path x y)
    (sq : (mk p).trans (mk u) = (mk u).trans (mk q)) :
    based (tail.trans u.symm) p = based tail q := by
  unfold based loopValue
  apply congrArg Inv.inv
  apply congrArg FundamentalGroup.fromPath
  simp only [Path.trans_symm,Path.symm_symm,mk_symm,mk_trans,trans_assoc]
  rw [← trans_assoc (mk p) (mk u),sq,trans_assoc,← trans_assoc (mk u).symm (mk u),symm_trans,refl_trans]

/-- Rotating the cut and traversing the two angular subintervals with any
continuous clocks preserves the actual oriented spatial closure. -/
theorem physical_clock {n : ℕ} (F : C(ℝ,Conf n)) (per : Periodic F 1)
    {a : ℝ} (c : Path a (a+1)) {K : Conf n} (cut : Path K K)
    (atCut : ∀ t, cut t = F (c t))
    (rawDisk : InDisk (periodicLoop F per)) (cutDisk : InDisk cut) :
    LinkIsotopic (component (periodicLoop F per)) (component cut) := by
  have start : F a = K := by rw [← c.source,← atCut,cut.source]
  let u : Path (F 0) K := {
    toFun := fun t => F ((t:ℝ)*a)
    continuous_toFun := F.continuous.comp (continuous_subtype_val.mul continuous_const)
    source' := by simp
    target' := by simpa using start }
  let G (p : I × I) := F ((1-(p.1:ℝ))*(p.2:ℝ)+p.1*c p.2)
  have gc : Continuous G := by dsimp [G]; fun_prop
  have sq := square_sides (periodicLoop F per) cut u u ⟨G,gc⟩
    (fun t => by simp [G,periodicLoop]) (fun t => by simpa [G] using (atCut t).symm)
    (fun t => by simp [G,u,c.source])
    (fun t => by
      change F ((1-(t:ℝ))*1+t*c 1) = F ((t:ℝ)*a)
      rw [c.target,show (1-(t:ℝ))*1+t*(a+1) = (t:ℝ)*a+1 by ring,per])
  let tail := standardTail K
  exact linkIsotopic_of_marked_loops (tail.trans u.symm) tail rawDisk cutDisk (remark tail _ _ u sq)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
