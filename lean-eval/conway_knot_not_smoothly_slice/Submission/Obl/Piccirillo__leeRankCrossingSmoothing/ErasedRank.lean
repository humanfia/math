import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.FaceRank
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SignedEquiv
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.EraseDifferential

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

variable {d : Diagram}

noncomputable section
attribute [local instance] smoothCircleFintype

def eraseRankEquiv (hd : d.Valid) (j : Crossing d) (h : 1 < d.word.length) :
    SignedRankEquiv (faceModel j) (diagramModel (eraseCrossing d j) (by rw [erase_length]; omega)) where
  e := eraseEnhancement j h
  sign a := eraseSign j a.val.1
  sq _ := eraseSign_sq _ _
  hom := erase_homDegree j h
  quant := erase_quantumDegree hd j h
  coeff z a := erase_coefficient j h a z
  rowSign _ := eraseSign j (oriented d)
  rowSq _ := eraseSign_sq _ _
  rows o a := by
    change totalRows _ _ o (eraseEnhancement j h a) * _ =
      eraseSign j (oriented d) * totalRows d _ o a.val
    rw [totalRows_erase]
    by_cases he : a.val.1 = oriented d
    · rw [he, mul_comm]
    · have hh : totalRows d (Nat.zero_lt_of_lt j.isLt) o a.val = 0 := by simp [totalRows, he]
      rw [hh, mul_zero, zero_mul]

theorem nonempty_face_rank (hd : d.Valid) (j : Crossing d) (h : 1 < d.word.length)
    (dual : Bool) (k : ℤ) : (faceModel j).rank dual k = rank (eraseCrossing d j) dual k :=
  ((eraseRankEquiv hd j h).rank_eq dual k).trans (diagramModel_rank _ _ _)

/-- With no differential, change of coordinates permutes the full filtered space. -/
private theorem filteredRank_top_le {I J : Type} [Fintype I] [Fintype J]
    (q : I → ℤ) (r : J → ℤ) (U : Matrix Bool I ℚ) (V : Matrix Bool J ℚ)
    (e : I ≃ J) (hq : ∀ i, r (e i) = q i) (hr : ∀ o i, V o (e i) = U o i)
    (dual : Bool) (k : ℤ) : filteredRank q U ⊤ dual k ≤ filteredRank r V ⊤ dual k := by
  have H := filteredRank_mono q r U V ⊤ ⊤ dual k 0 (signedMatrix e (fun _ => 1))
    (fun _ _ => trivial) (c := fun _ => 1) (hc := fun _ => one_ne_zero) (hf := ?_) (hr := ?_)
  · simpa only [add_zero] using H
  · intro j i h
    by_cases he : j = e i
    · simp [he, hq]
    · exact (h (by simp [signedMatrix, he])).elim
  · ext o a
    rw [mul_signedMatrix, Matrix.diagonal_mul, one_mul, mul_one, hr]

def tensorDegree {n : ℕ} (l : Fin n → Bool) : ℤ :=
  (n : ℤ) - 2 * (Nat.card {i : Fin n // l i = true} : ℤ)

def emptyModel (n : ℕ) : RankModel (Fin n → Bool) where
  hom _ := 0
  quant := tensorDegree
  D := 0
  rows o l := character o l

theorem emptyModel_rank (d : Diagram) (hw : d.word.length = 0) (dual : Bool) (k : ℤ) :
    (emptyModel d.strands).rank dual k = rank d dual k := by
  unfold rank
  rw [dite_eq_right (by omega : ¬ 0 < d.word.length)]
  let A := emptyModel d.strands
  let E : Grade A 0 ≃ (Fin d.strands → Bool) :=
    ⟨Subtype.val, fun l => ⟨l,rfl⟩, fun _ => rfl, fun _ => rfl⟩
  let U := A.rows.submatrix id (Subtype.val : Grade A 0 → _)
  let W : Matrix (Grade A (if dual then -1 else 1)) (Grade A 0) ℚ :=
    (A.DualD dual).submatrix Subtype.val Subtype.val
  have hw0 : W = 0 := by cases dual <;> rfl
  change filteredRank (fun a : Grade A 0 => tensorDegree a.val) U W.mulVecLin.ker dual k =
    filteredRank tensorDegree A.rows ⊤ dual k
  rw [hw0, Matrix.mulVecLin_zero, LinearMap.ker_zero]
  apply le_antisymm
  · exact filteredRank_top_le (fun a : Grade A 0 => tensorDegree a.val) tensorDegree U A.rows E
      (fun _ => rfl) (fun _ _ => rfl) dual k
  · exact filteredRank_top_le tensorDegree (fun a : Grade A 0 => tensorDegree a.val) A.rows U E.symm
      (fun _ => rfl) (fun _ _ => rfl) dual k

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
