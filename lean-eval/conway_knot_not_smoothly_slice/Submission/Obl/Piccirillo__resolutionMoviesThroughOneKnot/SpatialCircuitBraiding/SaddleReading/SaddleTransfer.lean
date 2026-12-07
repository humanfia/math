-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddleTransfer.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/SaddleTransfer.lean.
-- From this LOT tree, o011/x0019, SaddleTransfer.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleMovie
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfWarp

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites

open Function Set Submission.Lib.DiskMeridians Submission.Lib.BraidBands
open Submission.Lib.RibbonPresentation Submission.Lib.ClosedBraidTrace Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (mapConfigurations)
open Submission.Obl.Piccirillo__wordOfGeometricBraid (square_sides)
open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.WordTraces (polygon_of_wordClass)
open Path.Homotopic.Quotient
open scoped unitInterval
noncomputable section

private theorem based_across {X : Type*} [TopologicalSpace X] {a b c d e : X}
    (tail : Path e a) (p : Path a b) (q : Path c d) (u : Path a c) (v : Path b d)
    (r : Path b a) (sq : (mk p).trans (mk v) = (mk u).trans (mk q)) :
    based (tail.trans u) (q.trans ((v.symm.trans r).trans u)) = based tail (p.trans r) := by
  unfold based loopValue
  apply congrArg Inv.inv
  apply congrArg FundamentalGroup.fromPath
  simp only [Path.trans_symm,mk_symm,mk_trans,trans_assoc]
  rw [← trans_assoc (mk u) (mk q),← sq,trans_assoc,← trans_assoc (mk v) (mk v).symm,
    trans_symm,refl_trans,← trans_assoc (mk u) (mk u).symm,trans_symm,refl_trans]

/-- Transfer the exchange-square calculation to both original paths. The same
outside return path and the same marking are retained on the original braids. -/
theorem physical_words {m : ℕ} {a b : Conf (m+2)} (p₀ p₁ : Path a b)
    (r : Path b a) (tail : Path (standardConf _) a) {x y : ExchangeSite (Fin m)}
    (s : Path x y) (reverse : Bool) (u : Path a (exchangeBase x)) (v : Path b (exchangeBase y))
    (sq₀ : (mk p₀).trans (mk v) = (mk u).trans (mk (smooth s)))
    (sq₁ : (mk p₁).trans (mk v) = (mk u).trans (mk (switched s reverse))) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      based tail (p₀.trans r) = Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) w ∧
      based tail (p₁.trans r) = Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) (B.word++w) := by
  obtain ⟨w,B,hw,hB,ew,eb⟩ := saddle_words s reverse ((v.symm.trans r).trans u) (tail.trans u)
  exact ⟨w,B,hw,hB,(based_across tail _ _ _ _ r sq₀).symm.trans ew,
    (based_across tail _ _ _ _ r sq₁).symm.trans eb⟩

/-- A change of transverse coordinates over the local angular interval. -/
structure FiberChart where
  move : I → I → ℂ → ℂ
  cont : Continuous (fun p : (I × I) × ℂ => move p.1.1 p.1.2 p.2)
  inj : ∀ s t, Injective (move s t)
  start : ∀ t z, move 0 t z = z

private def FiberChart.act {n : ℕ} (D : FiberChart) : C((I × I) × Conf n,Conf n) :=
  mapConfigurations ContinuousMap.snd (fun p z => D.move p.1.1 p.1.2 z)
    (D.cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) (fun p => D.inj p.1.1 p.1.2)

private theorem FiberChart.act_points {n : ℕ} (D : FiberChart) (s t : I) (K : Conf n) :
    ((D.act ((s,t),K)).val : Set ℂ) = D.move s t '' (K.val : Set ℂ) := rfl

private theorem FiberChart.act_zero {n : ℕ} (D : FiberChart) (t : I) (K : Conf n) :
    D.act ((0,t),K) = K := by
  apply conf_ext
  rw [D.act_points,show D.move 0 t = id from funext (D.start t),image_id]

private def FiberChart.endpoint {n : ℕ} (D : FiberChart) (t : I) (K L : Conf n)
    (h : D.move 1 t '' (K.val : Set ℂ) = L.val) : Path K L where
  toFun s := D.act ((s,t),K)
  continuous_toFun := D.act.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  source' := D.act_zero _ _
  target' := conf_ext ((D.act_points ..).trans h)

private theorem FiberChart.square {n : ℕ} (D : FiberChart) {a b c d : Conf n} (p : Path a b) (q : Path c d)
    (ha : D.move 1 0 '' (a.val : Set ℂ) = c.val) (hb : D.move 1 1 '' (b.val : Set ℂ) = d.val)
    (map : ∀ t : I, D.move 1 t '' ((p t).val : Set ℂ) = (q t).val) :
    (Path.Homotopic.Quotient.mk p).trans (.mk (D.endpoint 1 b d hb)) =
      (Path.Homotopic.Quotient.mk (D.endpoint 0 a c ha)).trans (.mk q) := by
  let F : C(I × I,Conf n) := D.act.comp ((ContinuousMap.id _).prodMk (p.toContinuousMap.comp ContinuousMap.snd))
  apply square_sides _ _ _ _ F
  · exact fun t => D.act_zero _ _
  · exact fun t => conf_ext ((D.act_points ..).trans (map t))
  · intro t
    change D.act ((t,0),p 0) = D.act ((t,0),a)
    rw [p.source]
  · intro t
    change D.act ((t,1),p 1) = D.act ((t,1),b)
    rw [p.target]

/-- Point-set coordinates on the two physical angular intervals suffice. The
output classes use the supplied common outside and original marking path. -/
theorem chart_words {m : ℕ} {a b : Conf (m+2)} (p₀ p₁ : Path a b)
    (r : Path b a) (tail : Path (standardConf _) a) {x y : ExchangeSite (Fin m)}
    (s : Path x y) (reverse : Bool) (D : FiberChart)
    (sm : ∀ t : I, D.move 1 t '' ((p₀ t).val : Set ℂ) = ((smooth s t).val : Set ℂ))
    (sw : ∀ t : I, D.move 1 t '' ((p₁ t).val : Set ℂ) = ((switched s reverse t).val : Set ℂ)) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      based tail (p₀.trans r) = Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) w ∧
      based tail (p₁.trans r) = Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.wordClass (m+2) (B.word++w) := by
  have ha : D.move 1 0 '' (a.val : Set ℂ) = (exchangeBase x).val := by simpa only [Path.source] using sm 0
  have hb : D.move 1 1 '' (b.val : Set ℂ) = (exchangeBase y).val := by simpa only [Path.target] using sm 1
  exact physical_words p₀ p₁ r tail s reverse _ _ (D.square _ _ ha hb sm) (D.square _ _ ha hb sw)

/-- Read the actual oriented polygonal closures after changing coordinates
only in the local saddle interval. Disk bounds refer to the original pages. -/
theorem chart_movie {m : ℕ} {a b : Conf (m+2)} (p₀ p₁ : Path a b)
    (r : Path b a) (tail : Path (standardConf _) a) {x y : ExchangeSite (Fin m)}
    (s : Path x y) (reverse : Bool) (D : FiberChart)
    (sm : ∀ t : I, D.move 1 t '' ((p₀ t).val : Set ℂ) = ((smooth s t).val : Set ℂ))
    (sw : ∀ t : I, D.move 1 t '' ((p₁ t).val : Set ℂ) = ((switched s reverse t).val : Set ℂ))
    (h₀ : InDisk (p₀.trans r)) (h₁ : InDisk (p₁.trans r)) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
      LinkIsotopic (component (p₀.trans r)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
      LinkIsotopic (component (p₁.trans r)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  let A := Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.displayedLoops (m+2)
  have hn : 0 < m+2 := by omega
  obtain ⟨w,B,hw,hB,ew,eb⟩ := chart_words p₀ p₁ r tail s reverse D sm sw
  exact ⟨w,B,hw,hB,by simpa using insert_band hn B hB [] w (wordValid_nil _) hw,
    polygon_of_wordClass A hn hw tail _ h₀ ew,
    polygon_of_wordClass A hn (wordValid_append.mpr ⟨band_word_valid.mpr hB,hw⟩) tail _ h₁ eb⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
