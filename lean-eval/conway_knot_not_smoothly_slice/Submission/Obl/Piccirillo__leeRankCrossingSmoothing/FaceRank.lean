import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.RankMaps
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SmoothingRows

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

variable {d : Diagram}

noncomputable section
attribute [local instance] smoothCircleFintype

def diagramModel (d : Diagram) (h : 0 < d.word.length) : RankModel (Enhancement d) where
  hom := homDegree
  quant := quantumDegree
  D := fullDifferential d
  rows := totalRows d h

def faceModel (j : Crossing d) : RankModel (Face j (oriented d j)) where
  hom a := homDegree a.val
  quant := faceQuantumDegree
  D := faceDifferential j _
  rows := (totalRows d (Nat.zero_lt_of_lt j.isLt)).submatrix id Subtype.val

private def kernelRankWith {I J : Type} (fi : Fintype I) (q : I → ℤ)
    (U : Matrix Bool I ℚ) (D : Matrix J I ℚ) (dual : Bool) (k : ℤ) : ℕ :=
  let _ : Fintype I := fi
  filteredRank q U D.mulVecLin.ker dual k

private theorem kernelRankWith_congr {I J : Type} (f g : Fintype I) (q : I → ℤ)
    (U : Matrix Bool I ℚ) (D : Matrix J I ℚ) (dual : Bool) (k : ℤ) :
    kernelRankWith f q U D dual k = kernelRankWith g q U D dual k := by
  rw [Subsingleton.elim f g]

theorem diagramModel_rank (h : 0 < d.word.length) (dual : Bool) (k : ℤ) :
    (diagramModel d h).rank dual k = rank d dual k := by
  unfold rank
  rw [dite_eq_left h]
  let f := (inferInstance : Fintype (Grade (diagramModel d h) 0))
  let g := Submission.Lib.LeeMovieRank.basisFintype d 0
  cases dual with
  | false =>
    exact kernelRankWith_congr f g (fun a : Basis d 0 => quantumDegree a.val) (orientationRows d h)
      (fun (z : Basis d 1) (a : Basis d 0) => coefficient a.val z.val) false k
  | true =>
    exact kernelRankWith_congr f g (fun a : Basis d 0 => quantumDegree a.val) (orientationRows d h)
      (fun (z : Basis d (-1)) (a : Basis d 0) => coefficient z.val a.val) true k

private theorem dotMatrix_transpose (p : Node d) : (dotMatrix p).transpose = dotMatrix p := by
  ext z a
  have hc : a = dot p z ↔ z = dot p a := by
    constructor <;> rintro rfl <;> simp only [dot_twice]
  simp [Matrix.transpose_apply, dotMatrix, hc]

private theorem crossingDots_transpose (hd : d.Valid) (j : Crossing d) :
    (crossingDots hd j).transpose = crossingDots hd j := by
  simp only [crossingDots, Matrix.transpose_sub, dotMatrix_transpose]

private def dotOrId (hd : d.Valid) (j : Crossing d) (mark : Bool) :
    Matrix (Enhancement d) (Enhancement d) ℚ := if mark then crossingDots hd j else 1

private def markScale (hd : d.Valid) (j : Crossing d) (mark o : Bool) : ℚ :=
  if mark then saddleScale hd j o else 1

private theorem markScale_ne (hd : d.Valid) (j : Crossing d) (mark o : Bool) :
    markScale hd j mark o ≠ 0 := by
  cases mark <;> simp [markScale, saddleScale_ne_zero]

private theorem rows_dotOrId (hd : d.Valid) (h : 0 < d.word.length) (j : Crossing d) (mark : Bool) :
    totalRows d h * dotOrId hd j mark = Matrix.diagonal (markScale hd j mark) * totalRows d h := by
  cases mark
  · change totalRows d h * 1 = Matrix.diagonal (fun _ : Bool => (1 : ℚ)) * totalRows d h
    rw [Matrix.mul_one, Matrix.diagonal_one, Matrix.one_mul]
  · exact totalRows_crossingDots hd h j

private theorem rows_from_face (hd : d.Valid) (j : Crossing d) (mark : Bool) :
    (diagramModel d (Nat.zero_lt_of_lt j.isLt)).rows *
      (dotOrId hd j mark).submatrix id (Subtype.val : Face j (oriented d j) → Enhancement d) =
        Matrix.diagonal (markScale hd j mark) * (faceModel j).rows := by
  ext o a
  exact congrFun (congrFun (rows_dotOrId hd (Nat.zero_lt_of_lt j.isLt) j mark) o) a.val

private theorem rows_to_face (hd : d.Valid) (j : Crossing d) (mark : Bool) :
    (faceModel j).rows * (dotOrId hd j mark).submatrix Subtype.val id =
      Matrix.diagonal (markScale hd j mark) * (diagramModel d (Nat.zero_lt_of_lt j.isLt)).rows := by
  let R := totalRows d (Nat.zero_lt_of_lt j.isLt)
  ext o a
  change (∑ x : Face j (oriented d j), R o x.val * dotOrId hd j mark x.val a) = _
  trans (R * dotOrId hd j mark) o a
  · symm
    apply sum_on_support
    intro x hx
    have hn : x.1 ≠ oriented d := fun h => hx (congrFun h j)
    simp [R, totalRows, hn]
  · exact congrFun (congrFun (rows_dotOrId hd (Nat.zero_lt_of_lt j.isLt) j mark) o) a

private def inwardT (hd : d.Valid) (j : Crossing d) (dual : Bool) :
    Matrix (Enhancement d) (Face j (oriented d j)) ℚ :=
  if dual then (smoothingOut hd j _).transpose else smoothingIn hd j _

private def outwardT (hd : d.Valid) (j : Crossing d) (dual : Bool) :
    Matrix (Face j (oriented d j)) (Enhancement d) ℚ :=
  if dual then (smoothingIn hd j _).transpose else smoothingOut hd j _

private theorem inward_formula (hd : d.Valid) (j : Crossing d) (dual : Bool) :
    inwardT hd j dual = (dotOrId hd j (if dual then oriented d j else !oriented d j)).submatrix
      id (Subtype.val : Face j (oriented d j) → Enhancement d) := by
  cases dual <;> by_cases he : oriented d j = true <;>
    simp [inwardT, smoothingIn, smoothingOut, dotOrId, he, Matrix.transpose_submatrix,
      crossingDots_transpose]

private theorem outward_formula (hd : d.Valid) (j : Crossing d) (dual : Bool) :
    outwardT hd j dual = (dotOrId hd j (if dual then !oriented d j else oriented d j)).submatrix
      (Subtype.val : Face j (oriented d j) → Enhancement d) id := by
  cases dual <;> by_cases he : oriented d j = true <;>
    simp [outwardT, smoothingIn, smoothingOut, dotOrId, he, Matrix.transpose_submatrix,
      crossingDots_transpose]

def inwardMap (hd : d.Valid) (j : Crossing d) (dual : Bool) :
    RankMap (faceModel j) (diagramModel d (Nat.zero_lt_of_lt j.isLt)) dual (-1) where
  T := inwardT hd j dual
  commutes := by
    cases dual
    · exact smoothingIn_chain hd j _
    · simpa only [RankModel.DualD, ite_true, inwardT, diagramModel, faceModel, Matrix.transpose_mul]
        using congrArg Matrix.transpose (smoothingOut_chain hd j (oriented d j)).symm
  graded z a hn := by
    cases dual
    · exact (smoothingIn_degrees hd j _ z a hn).1
    · exact (smoothingOut_degrees hd j _ a z hn).1.symm
  filtered z a hn := by
    cases dual
    · exact (smoothingIn_degrees hd j _ z a hn).2
    · change -faceQuantumDegree a + (-1) ≤ -quantumDegree z
      have := (smoothingOut_degrees hd j _ a z hn).2
      omega
  scale := markScale hd j (if dual then oriented d j else !oriented d j)
  scale_ne := markScale_ne hd j _
  onRows := by rw [inward_formula]; exact rows_from_face hd j _

def outwardMap (hd : d.Valid) (j : Crossing d) (dual : Bool) :
    RankMap (diagramModel d (Nat.zero_lt_of_lt j.isLt)) (faceModel j) dual (-1) where
  T := outwardT hd j dual
  commutes := by
    cases dual
    · exact smoothingOut_chain hd j _
    · simpa only [RankModel.DualD, ite_true, outwardT, diagramModel, faceModel, Matrix.transpose_mul]
        using congrArg Matrix.transpose (smoothingIn_chain hd j (oriented d j)).symm
  graded z a hn := by
    cases dual
    · exact (smoothingOut_degrees hd j _ z a hn).1
    · exact (smoothingIn_degrees hd j _ a z hn).1.symm
  filtered z a hn := by
    cases dual
    · exact (smoothingOut_degrees hd j _ z a hn).2
    · change -quantumDegree a + (-1) ≤ -faceQuantumDegree z
      have := (smoothingIn_degrees hd j _ a z hn).2
      omega
  scale := markScale hd j (if dual then !oriented d j else oriented d j)
  scale_ne := markScale_ne hd j _
  onRows := by rw [outward_formula]; exact rows_to_face hd j _

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
