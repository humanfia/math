-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddleSites.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/SaddleSites.lean.
-- From this LOT tree, o011/x0019, SaddleSites.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__halfTwistOfBranchMeridian.ReferenceExchange
import Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.BandFactors
import Submission.Obl.Piccirillo__wordOfGeometricBraid
import Submission.Obl.Piccirillo__wordOfGeometricBraid.WordSubgroup
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.LoopRun

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites

open Set Function
open Submission.Lib.DiskMeridians Submission.Lib.BraidBands
open Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (loopValue_trans loopValue_homotopic)
open scoped unitInterval
noncomputable section

/-- Follow the exchange and the moving exterior configuration at the same angular time. -/
def diagonal {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X,Y)}
    (F : f.Homotopy f) {a b : X} (p : Path a b) : Path (f a) (f b) where
  toFun t := F (t,p t)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk p.continuous)
  source' := by simp
  target' := by simp

/-- Move the exchange to the initial page of the interval, while allowing every
point of the exterior configuration to travel along its prescribed path. -/
theorem diagonal_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X,Y)}
    (F : f.Homotopy f) {a b : X} (p : Path a b) :
    (diagonal F p).Homotopic ((F.evalAt a).trans (p.map f.continuous)) := by
  let G : C(I × I,Y) := F.toContinuousMap.comp (.prodMap (.id _) p)
  let d : Path ((0,0):I×I) (1,1) := Path.id.prod Path.id
  let e : Path ((0,0):I×I) (1,1) := (Path.id.trans (.refl _)).prod ((Path.refl _).trans Path.id)
  let h : d.Homotopy e := Path.Homotopic.prodHomotopy (.symm (.transRefl _)) (.symm (.reflTrans _))
  refine ⟨((h.map G).pathCast ?_ ?_).cast ?_ ?_⟩
  all_goals aesop (add simp [G,d,e,diagonal,Path.trans_apply])

def exchangeFamily (m : ℕ) (rev : Bool) : (exchangeBase (m := m)).Homotopy exchangeBase :=
  if rev then (exchangeHomotopy parabolicPhase).symm else exchangeHomotopy parabolicPhase

abbrev smooth {m : ℕ} {x y : ExchangeSite (Fin m)} (s : Path x y) := s.map exchangeBase.continuous

def switched {m : ℕ} {x y : ExchangeSite (Fin m)} (s : Path x y) (rev : Bool) :=
  diagonal (exchangeFamily m rev) s

def based {X : Type*} [TopologicalSpace X] {a b : X} (tail : Path a b) (p : Path b b) :
    FundamentalGroup X a := loopValue ((tail.trans p).trans tail.symm)

theorem based_eq {X : Type*} [TopologicalSpace X] {a b : X} (tail : Path a b) (p : Path b b) :
    based tail p = FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm (loopValue p) := by
  unfold based loopValue
  rw [map_inv]
  apply congrArg Inv.inv
  apply congrArg FundamentalGroup.fromPath
  open Path.Homotopic.Quotient in
    change mk ((tail.trans p).trans tail.symm) = (mk tail.symm).symm.trans ((mk p).trans (mk tail.symm))
  simp only [← Path.Homotopic.Quotient.mk_symm,Path.symm_symm,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

private theorem positive_conj {m : ℕ} (x : ExchangeSite (Fin m)) (tail : Path (standardConf _) (exchangeBase x)) :
    IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm
      (FundamentalGroup.fromPath (.mk ((exchangeHomotopy parabolicPhase).evalAt x))))
      ((Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.displayedLoops (m+2)).generator 1) := by
  have e := Path.Homotopic.Quotient.eq.mpr (homotopic_exchange_loops x clockwise_homotopic_parabolic)
  rw [← e]
  exact clockwise_exchange_conjugate _ x tail

private theorem exchanged_band {m : ℕ} (x : ExchangeSite (Fin m)) (rev : Bool)
    (tail : Path (standardConf _) (exchangeBase x)) :
    ∃ B : Band, B.Valid (m+2) ∧
      Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) B.word =
        based tail ((exchangeFamily m rev).evalAt x) := by
  let A := Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.displayedLoops (m+2)
  apply Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.exists_band_of_conjugate
    (Submission.Piccirillo.wordOfGeometricBraid _ (by omega) A)
  obtain ⟨g,hg⟩ := isConj_iff.mp (positive_conj x tail).symm
  rw [based_eq]
  cases rev
  · refine ⟨g,1,by norm_num,?_⟩
    change FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm ((FundamentalGroup.fromPath (.mk ((exchangeHomotopy parabolicPhase).evalAt x)))⁻¹) = _
    rw [map_inv,← hg]
    group
  · refine ⟨g,-1,by norm_num,?_⟩
    change FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm ((FundamentalGroup.fromPath (.mk (((exchangeHomotopy parabolicPhase).evalAt x).symm)))⁻¹) = _
    have e (p : Path (exchangeBase x) (exchangeBase x)) :
        (FundamentalGroup.fromPath (.mk p.symm))⁻¹ = FundamentalGroup.fromPath (.mk p) := by
      change ((FundamentalGroup.fromPath (.mk p))⁻¹)⁻¹ = _; exact inv_inv _
    rw [e,← hg]
    change _ = g * (A.generator (-1))⁻¹ * g⁻¹
    rw [Submission.Obl.Piccirillo__wordOfGeometricBraid.generator_neg,inv_inv]

/-- Simultaneous braiding of the complementary resolutions across a single
local saddle gives actual words differing by one transported signed band. -/
theorem saddle_words {m : ℕ} {x y : ExchangeSite (Fin m)} (s : Path x y) (rev : Bool)
    (outside : Path (exchangeBase y) (exchangeBase x)) (tail : Path (standardConf _) (exchangeBase x)) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      based tail ((smooth s).trans outside) = Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) w ∧
      based tail ((switched s rev).trans outside) =
        Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) (B.word++w) := by
  let A := Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.displayedLoops (m+2)
  obtain ⟨B,hB,wb⟩ := exchanged_band x rev tail
  obtain ⟨w,hw,ew⟩ := Submission.Piccirillo.wordOfGeometricBraid _ (by omega) A (based tail ((smooth s).trans outside))
  refine ⟨w,B,hw,hB,ew.symm,?_⟩
  rw [Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass_append,wb,show
    Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) w = _ from ew]
  simp only [based_eq,← map_mul,← loopValue_trans]
  apply congrArg
  apply loopValue_homotopic
  exact ((diagonal_homotopic (exchangeFamily m rev) s).hcomp (Path.Homotopic.refl outside)).trans
    (Path.Homotopic.trans_assoc _ _ _)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
