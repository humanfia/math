import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SmoothingRows
import Submission.Obl.Piccirillo__leeKnotHomologyDimension

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section

attribute [local instance] smoothCircleFintype

variable {d : Diagram}

private theorem coefficient_same_resolution {a z : Enhancement d} (h : a.1 = z.1) :
    coefficient a z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hn : ¬ cubeEdge j a.1 z.1 := by
    rintro ⟨ha, hz, _⟩
    rw [h, hz] at ha
    contradiction
  simp only [hn, false_and, ite_false]

/-- Across a crossing, the two dot actions on its incident strands coincide, for both
orientations of the matrix coefficient. -/
private theorem crossingDots_mul_entry (hd : d.Valid) {j : Crossing d} {a z : Enhancement d}
    (h : a.1 j ≠ z.1 j) (dual : Bool) :
    (crossingDots hd j * (if dual then (fullDifferential d).transpose else fullDifferential d)) z a = 0 := by
  let p : Node d := (j, leftStrand hd j)
  let q : Node d := (j, rightStrand hd j)
  have hp : incident j p := ⟨Or.inl rfl, Or.inl (leftStrand_succ hd j)⟩
  have hq : incident j q := ⟨Or.inl rfl, Or.inr rfl⟩
  cases dual <;> simp only [crossingDots, Matrix.sub_mul, Matrix.sub_apply, dotMatrix_mul,
    Matrix.transpose_apply, Bool.false_eq_true, ite_false, ite_true, sub_eq_zero]
  · exact (coefficient_dot p a z).symm.trans (coefficient_dot_incident h hp hq)
  · exact (coefficient_dot_incident (Ne.symm h) hp hq).trans (coefficient_dot q z a).symm

/-- The alternating evaluations vanish on the image of the full differential and
on the image of its transpose. -/
theorem totalRows_annihilate (hd : d.Valid) (h : 0 < d.word.length) (dual : Bool) :
    totalRows d h * (if dual then (fullDifferential d).transpose else fullDifferential d) = 0 := by
  let R := totalRows d h
  let D := if dual then (fullDifferential d).transpose else fullDifferential d
  change R * D = 0
  ext o a
  by_cases ha : a.1 = oriented d
  · apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z.1 = oriented d
    · have hs := ha.trans hz.symm
      have hD : D z a = 0 := by
        cases dual
        · exact coefficient_same_resolution hs
        · exact coefficient_same_resolution hs.symm
      exact mul_eq_zero_of_right _ hD
    · simp [R, totalRows, hz]
  · obtain ⟨j, hj⟩ : ∃ j, a.1 j ≠ oriented d j := by simpa [funext_iff] using ha
    have hprod : (R * (crossingDots hd j * D)) o a = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z.1 = oriented d
      · exact mul_eq_zero_of_right _ (crossingDots_mul_entry hd (z := z) (hz ▸ hj) dual)
      · simp [R, totalRows, hz]
    rw [← Matrix.mul_assoc, show R * crossingDots hd j = _ from totalRows_crossingDots hd h j,
      Matrix.mul_assoc, Matrix.diagonal_mul] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left (saddleScale_ne_zero hd j o)

open Submission.Lib

abbrev braidDiagram (b : BraidLee.KnotBraid) : Diagram := ⟨b.strands, b.word⟩

theorem braidWord_pos (b : BraidLee.KnotBraid) : 0 < b.word.length :=
  List.length_pos_iff.mpr b.nonempty

theorem braidDiagram_valid (b : BraidLee.KnotBraid) : (braidDiagram b).Valid := by
  have hpos := braidWord_pos b
  have h := (b.valid b.word[0] (List.getElem_mem (h := braidWord_pos b))).2
  exact ⟨Nat.zero_lt_of_lt h, b.valid⟩

private theorem oriented_degree (b : BraidLee.KnotBraid) (a : Enhancement (braidDiagram b))
    (ha : a.1 = oriented (braidDiagram b)) : homDegree a = 0 := by
  change (ones a.1 : ℤ) - _ = 0
  rw [ha]
  exact Submission.Obl.Piccirillo__leeKnotHomologyDimension.degree_canonical b false

abbrev braidRows (b : BraidLee.KnotBraid) : Matrix Bool (BraidLee.Basis b 0) ℚ :=
  orientationRows (braidDiagram b) (braidWord_pos b)

attribute [local instance] LeeFiltered.basisFintype

private abbrev allEnhancements (d : Diagram) : Fintype (Enhancement d) := inferInstance

private theorem rows_truncated (b : BraidLee.KnotBraid) (dual : Bool) (o : Bool)
    (a : Enhancement (braidDiagram b)) :
    (∑ z : BraidLee.Basis b 0, braidRows b o z *
      (if dual then coefficient z.val a else coefficient a z.val)) = 0 := by
  let d := braidDiagram b
  let _ := allEnhancements d
  let h := braidWord_pos b
  let D := if dual then (fullDifferential d).transpose else fullDifferential d
  have hs := sum_on_support (fun z : Enhancement d => homDegree z = 0)
    (fun z => totalRows d h o z * D z a) (by
      intro z hz
      have hn : z.1 ≠ oriented d := fun h => hz (oriented_degree b z h)
      simp [totalRows, hn])
  have he := congrFun (congrFun (totalRows_annihilate (braidDiagram_valid b) h dual) o) a
  change (∑ z, totalRows d h o z * D z a) = 0 at he
  rw [hs] at he
  rw [show LeeFiltered.basisFintype b 0 = Subtype.fintype (fun z : Enhancement d => homDegree z = 0)
    from Subsingleton.elim _ _]
  cases dual <;> exact he

theorem rows_incoming (b : BraidLee.KnotBraid) : braidRows b * LeeFiltered.inMatrix b = 0 := by
  ext o a
  exact rows_truncated b false o a.val

theorem rows_outgoing_transpose (b : BraidLee.KnotBraid) :
    braidRows b * (BraidLee.differential b 0).transpose = 0 := by
  ext o a
  exact rows_truncated b true o a.val

/-- Evaluating the two rows on the all-unit tensor and on the tensor with a single
X on the first strand gives two linearly independent columns. -/
theorem braidRows_rank (b : BraidLee.KnotBraid) : (braidRows b).rank = 2 := by
  let d := braidDiagram b
  let h := braidWord_pos b
  let p : Node d := (⟨0, h⟩, ⟨0, (braidDiagram_valid b).1⟩)
  let u : Enhancement d := ⟨oriented d, fun _ => false⟩
  let u₀ : BraidLee.Basis b 0 := ⟨u, oriented_degree b u rfl⟩
  let u₁ : BraidLee.Basis b 0 := ⟨dot p u, u₀.property⟩
  have hu (o : Bool) : totalRows d h o u = 1 := by simp [u, totalRows, character]
  have hv (o : Bool) : braidRows b o u₁ = rowEigen o p.2 := by
    change totalRows d h o (dot p u) = _
    rw [totalRows_dot, hu, mul_one]
  have hinj : Function.Injective (braidRows b).transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v he
    have h₀ := congrFun he u₀
    have h₁ := congrFun he u₁
    change (∑ o : Bool, braidRows b o u₀ * v o) = 0 at h₀
    change (∑ o : Bool, braidRows b o u₁ * v o) = 0 at h₁
    change (∑ o : Bool, totalRows d h o u * v o) = 0 at h₀
    simp only [Fintype.sum_bool, hu, one_mul] at h₀
    simp only [Fintype.sum_bool, hv] at h₁
    norm_num [rowEigen, p] at h₁
    funext o
    cases o <;> change _ = 0 <;> linarith
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card]
  rfl

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid
