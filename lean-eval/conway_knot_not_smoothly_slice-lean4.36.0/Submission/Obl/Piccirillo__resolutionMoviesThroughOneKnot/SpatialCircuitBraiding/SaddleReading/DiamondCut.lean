-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/DiamondCut.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/DiamondCut.lean.
-- From this LOT tree, o011/x0019, DiamondCut.lean at e0207a2 (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.FlatDiamond
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.TruncatePair

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Function Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BandedUnlink
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_ext)
open SaddleBox (cutSide truncate_opposites)
noncomputable section

def corners : Set R3 := range input ∪ range output

private def xForm (i : Bool) : R3 →L[ℝ] ℝ := sign i • EuclideanSpace.proj 0
private def zForm (j : Bool) : R3 →L[ℝ] ℝ := sign j • EuclideanSpace.proj 2

private theorem xi (i j : Bool) : xForm i (input j) = (if i = j then 1 else -1) := by
  cases i <;> cases j <;> norm_num [xForm,input,sign,mkR3,EuclideanSpace.proj]
private theorem zo (i j : Bool) : zForm i (output j) = (if i = j then 1 else -1) := by
  cases i <;> cases j <;> norm_num [zForm,output,sign,mkR3,EuclideanSpace.proj]
private theorem crossX (i j : Bool) : xForm i (output j) = 0 := by simp [xForm,output,mkR3,EuclideanSpace.proj]
private theorem crossZ (i j : Bool) : zForm i (input j) = 0 := by simp [zForm,input,mkR3,EuclideanSpace.proj]

theorem neg_input (i : Bool) : -input i = input (!i) := by
  cases i <;> apply mk_ext <;> simp [input,mkR3,sign]
theorem neg_output (i : Bool) : -output i = output (!i) := by
  cases i <;> apply mk_ext <;> simp [output,mkR3,sign]

private theorem sector_free {C : Set R3} {rev : Bool} (clear : C ∩ flatStrip rev '' strip ⊆ corners)
    (i j : Bool) : C ∩ convexHull ℝ {0,input i,output j} ⊆ {input i,output j} := by
  let W := xForm i + zForm j
  have side : convexHull ℝ ({0,input i,output j} : Set R3) ⊆ W ⁻¹' Ici 0 := by
    apply convexHull_min _ ((convex_Ici (0:ℝ)).affine_preimage W.toLinearMap.toAffineMap)
    simp [W,insert_subset_iff,xi,zo,crossX,crossZ]
  rintro x ⟨hc,ht⟩
  have pos : 0 ≤ W x := side ht
  rcases clear ⟨hc,flat_sector rev i j ht⟩ with ⟨k,rfl⟩|⟨k,rfl⟩
  · by_cases e : i=k
    · exact Or.inl (congrArg input e.symm)
    · norm_num [W,xi,crossZ,e] at pos
  · by_cases e : j=k
    · exact Or.inr (congrArg output e.symm)
    · norm_num [W,zo,crossX,e] at pos

/-- Shrink the actual pair of marked boundary edges while fixing the full
exterior pointwise. Both arc images and the orientation-defining endpoints are retained. -/
theorem truncate_diamond {C : Set R3} (hC : IsClosed C) {rev : Bool}
    (clear : C ∩ flatStrip rev '' strip ⊆ corners) {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (sw : Bool) :
    ∃ H : TopAmbientIsotopy, (∀ t, EqOn (H.H t) id (C ∪ corners)) ∧
      ∀ i : Bool, let j := if sw then !i else i
        H.H 1 '' segment ℝ (input i) (output j) = cutSide (input i) (output j) (inRadius q i) (outRadius q) := by
  let j := if sw then false else true
  have s₁ := sector_free clear true j
  have s₂ := sector_free clear false (!j)
  have s₂' : C ∩ convexHull ℝ {0,-input true,-output j} ⊆ {-input true,-output j} := by
    simpa only [neg_input,neg_output,Bool.not_true] using s₂
  obtain ⟨H,pos,neg,fix⟩ := truncate_opposites (input true) (output j) (xForm true) (zForm j)
    (by simp [xi]) (crossX ..) (crossZ ..) (by simp [zo])
    (radius_mem hq true).1 (radius_mem hq true).2 (radius_mem hq false).1
    (radius_mem hq false).2 hC s₁ s₂'
  refine ⟨H,?_,?_⟩
  · intro t x hx
    apply fix t
    rcases hx with h|⟨i,rfl⟩|⟨i,rfl⟩
    · exact Or.inl h
    · cases i <;> simp [neg_input]
    · cases i <;> cases sw <;> simp [j,neg_output]
  · intro i
    cases i
    · cases sw <;> simpa [j,neg_input,neg_output] using neg
    · cases sw <;> simpa [j] using pos

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
