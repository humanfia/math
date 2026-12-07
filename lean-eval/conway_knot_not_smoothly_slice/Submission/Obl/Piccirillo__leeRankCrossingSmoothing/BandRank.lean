import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.ErasedRank

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

variable {d : Diagram}

noncomputable section
attribute [local instance] smoothCircleFintype

private theorem only_crossing (hw : d.word.length = 1) (j k : Crossing d) : k = j :=
  Fin.ext (by have := k.isLt; have := j.isLt; omega)

private theorem only_oriented (hw : d.word.length = 1) (j : Crossing d) (a : Face j (oriented d j)) :
    a.val.1 = oriented d := by
  funext k
  rw [only_crossing hw j k]
  exact a.property

/-- The oriented face of a one-letter word has a free 1/X label on each strand. -/
def singleLabels (j : Crossing d) (hw : d.word.length = 1) :
    Face j (oriented d j) ≃ (Fin d.strands → Bool) where
  toFun a i := a.val.2 (circleOf _ (⟨0, by omega⟩, i))
  invFun l := ⟨⟨oriented d, fun c => l (orientedColumns d (by omega) c)⟩, rfl⟩
  left_inv a := by
    have he := only_oriented hw j a
    rcases a with ⟨⟨s, l⟩, ha⟩
    change s = oriented d at he
    subst s
    apply Subtype.ext
    apply congrArg (fun l : Circle (oriented d) → Bool => (⟨oriented d, l⟩ : Enhancement d))
    funext c
    exact congrArg l ((orientedColumns d (by omega)).symm_apply_apply c)
  right_inv _ := rfl

private theorem ones_single (j : Crossing d) (hw : d.word.length = 1) (s : Resolution d) :
    ones s = (s j).toNat := by
  have hu : (Finset.univ : Finset (Crossing d)) = {j} := by
    ext k
    simp [only_crossing hw j k]
  delta ones
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, hu]
  cases he : s j <;> simp [Finset.filter_singleton, he]

private theorem single_count (j : Crossing d) (hw : d.word.length = 1) (p : ℤ → Bool) :
    d.word.countP p = (p d.word[j.val]).toNat := by
  have hn : (d.word.eraseIdx j.val).length = 0 := by
    rw [List.length_eraseIdx_of_lt j.isLt, hw]
  simpa [List.eq_nil_of_length_eq_zero hn] using countP_at_erase d.word j p

private theorem single_hom (j : Crossing d) (hw : d.word.length = 1) (a : Face j (oriented d j)) :
    homDegree a.val = 0 := by
  rw [homDegree, ones_single j hw, a.property, single_count j hw]
  exact sub_self _

private theorem single_quant (hd : d.Valid) (j : Crossing d) (hw : d.word.length = 1)
    (a : Face j (oriented d j)) : tensorDegree (singleLabels j hw a) = faceQuantumDegree a := by
  obtain ⟨l,rfl⟩ := (singleLabels j hw).symm.surjective a
  rw [(singleLabels j hw).apply_symm_apply]
  let e := orientedColumns d (by omega)
  have hc : Nat.card (Circle (oriented d)) = d.strands := (Nat.card_congr e).trans (Nat.card_fin _)
  have hx : xCount ⟨oriented d, fun c => l (e c)⟩ = Nat.card {i : Fin d.strands // l i = true} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  change tensorDegree l = quantumDegree ⟨oriented d, fun c => l (e c)⟩ + _
  rw [quantumDegree, hx, hc, ones_single j hw, single_count j hw, single_count j hw]
  have hz : d.word[j.val] ≠ 0 := Int.natAbs_ne_zero.mp (hd.2 _ (List.getElem_mem _)).1.ne'
  simp only [oriented, show d.word[j] = d.word[j.val] from rfl, tensorDegree]
  rcases lt_or_gt_of_ne hz with hn | hp
  · simp [hn, hn.not_gt]; omega
  · simp [hp, hp.not_gt]

private theorem single_coefficient (j : Crossing d) (hw : d.word.length = 1)
    (a z : Face j (oriented d j)) : coefficient a.val z.val = 0 := by
  unfold coefficient
  apply Finset.sum_eq_zero
  intro k _
  have h : ¬ cubeEdge k a.val.1 z.val.1 := by
    rw [only_oriented hw j a, only_oriented hw j z]
    exact fun he => (show false ≠ true by decide) (he.1.symm.trans he.2.1)
  simp [h]

def singleRankEquiv (hd : d.Valid) (j : Crossing d) (hw : d.word.length = 1) :
    SignedRankEquiv (faceModel j) (emptyModel d.strands) where
  e := singleLabels j hw
  sign _ := 1
  sq _ := by norm_num
  hom a := (single_hom j hw a).symm
  quant := single_quant hd j hw
  coeff z a := by
    change 1 * coefficient a.val z.val = (0 : ℚ) * 1
    rw [single_coefficient j hw, one_mul, zero_mul]
  rowSign _ := 1
  rowSq _ := by norm_num
  rows o a := by
    change character o (singleLabels j hw a) * 1 = 1 * totalRows d _ o a.val
    rw [mul_one, one_mul]
    exact (ite_eq_left (only_oriented hw j a)).symm

theorem face_rank_eq_erased (hd : d.Valid) (j : Crossing d) (dual : Bool) (k : ℤ) :
    (faceModel j).rank dual k = rank (eraseCrossing d j) dual k := by
  have hp := Nat.zero_lt_of_lt j.isLt
  by_cases h : 1 < d.word.length
  · exact nonempty_face_rank hd j h dual k
  · have hw : d.word.length = 1 := by omega
    have he : (eraseCrossing d j).word.length = 0 := by rw [erase_length, hw]
    exact ((singleRankEquiv hd j hw).rank_eq dual k).trans (emptyModel_rank _ he dual k)

/-- At either endpoint of a band the two tested ranks can lose at most one
filtration level, for ordinary cycles and for dual cycles. -/
theorem rank_crossing (hd : d.Valid) (j : Crossing d) (dual : Bool) (k : ℤ) :
    rank (eraseCrossing d j) dual k ≤ rank d dual (k - 1) ∧
      rank d dual k ≤ rank (eraseCrossing d j) dual (k - 1) := by
  constructor
  · rw [← face_rank_eq_erased hd j]
    rw [← diagramModel_rank (Nat.zero_lt_of_lt j.isLt)]
    exact (inwardMap hd j dual).rank_le k
  · rw [← face_rank_eq_erased hd j]
    rw [← diagramModel_rank (Nat.zero_lt_of_lt j.isLt)]
    exact (outwardMap hd j dual).rank_le k

theorem band_rank (a b : Diagram) (hm : Move a b 1) (_ : a.Valid) (hb : b.Valid)
    (dual : Bool) (k : ℤ) :
    rank a dual k ≤ rank b dual (k-1) ∧ rank b dual k ≤ rank a dual (k-1) := by
  cases hm with
  | band n u v g =>
    let d : Diagram := ⟨n, u ++ [g] ++ v⟩
    let j : Crossing d := ⟨u.length, by simp [d]⟩
    have hshort : eraseCrossing d j = (⟨n, u ++ v⟩ : Diagram) := by
      change Diagram.mk n ((u ++ [g] ++ v).eraseIdx u.length) = _
      simp [List.append_assoc, List.eraseIdx_append_of_length_le]
    rw [← hshort]
    exact rank_crossing (d := d) hb j dual k

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
