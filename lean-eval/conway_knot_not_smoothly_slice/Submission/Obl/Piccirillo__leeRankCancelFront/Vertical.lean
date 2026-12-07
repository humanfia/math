import Submission.Obl.Piccirillo__leeRankCancelFront.Pair

namespace Submission.Obl.Piccirillo__leeRankCancelFront

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section
attribute [local instance] smoothCircleFintype

open Submission.Lib.LeeDigon

variable {d : Diagram} (B : Digon d)

private def firstFace (a : Subtype (Vertical B)) : Face B.first (oriented d B.first) :=
  ⟨a.val,a.property.1⟩

private def twoFaces : Subtype (Vertical B) ≃
    {a : Face B.first (oriented d B.first) // a.val.1 B.second = oriented d B.second} where
  toFun a := ⟨firstFace B a,a.property.2⟩
  invFun a := ⟨a.val.val,a.val.property,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (hl : 1 < d.word.length) (j : Crossing (eraseCrossing d B.first))
    (hj : keepRow B.first j = B.second)

private def eraseFirst : Subtype (Vertical B) ≃ Face j (oriented _ j) :=
  (twoFaces B).trans ((eraseEnhancement B.first hl).subtypeEquiv (fun a => by
    change (a.val.1 B.second = oriented d B.second) ↔
      (a.val.1 (keepRow B.first j) = oriented _ j)
    rw [← keep_oriented, hj]))

/-- After deleting the first crossing, the second is still fixed to its
oriented face. Its normalization shift cancels the shift of the first. -/
def verticalEquiv (hd : d.Valid) (opp : oriented d B.second = !oriented d B.first) :
    SignedRankEquiv (restrictModel (diagramModel d (Nat.zero_lt_of_lt B.first.isLt)) (Vertical B))
      (faceModel j) where
  e := eraseFirst B hl j hj
  sign v := eraseSign B.first v.val.1
  sq v := eraseSign_sq _ _
  hom v := erase_homDegree B.first hl (firstFace B v)
  quant v := by
    change quantumDegree (eraseEnhancement B.first hl (firstFace B v)) +
      (if oriented (eraseCrossing d B.first) j then 1 else -1) = quantumDegree v.val
    rw [erase_quantumDegree hd, ← keep_oriented, hj, opp]
    change quantumDegree v.val + (if oriented d B.first then 1 else -1) + _ = _
    cases oriented d B.first <;> simp
  coeff z a := erase_coefficient B.first hl (firstFace B a) (firstFace B z)
  rowSign _ := eraseSign B.first (oriented d)
  rowSq _ := eraseSign_sq _ _
  rows o v := (eraseRankEquiv hd B.first hl).rows o (firstFace B v)

include hl hj in
theorem vertical_rank_erased (hd : d.Valid) (opp : oriented d B.second = !oriented d B.first)
    (hc : (eraseCrossing d B.first).Valid) (dual : Bool) (k : ℤ) :
    (restrictModel (diagramModel d (Nat.zero_lt_of_lt B.first.isLt)) (Vertical B)).rank dual k =
      rank (eraseCrossing (eraseCrossing d B.first) j) dual k :=
  ((verticalEquiv B hl j hj hd opp).rank_eq dual k).trans (face_rank_eq_erased hc j dual k)

end
end Submission.Obl.Piccirillo__leeRankCancelFront
