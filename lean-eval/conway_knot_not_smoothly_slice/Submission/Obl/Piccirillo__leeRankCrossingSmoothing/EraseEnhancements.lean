import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.EraseCrossing
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SmoothingMaps

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

variable {d : Diagram}

noncomputable section

def rowPartition (j : Crossing d) (h : 1 < d.word.length) :
    Unit ⊕ Crossing (eraseCrossing d j) ≃ Crossing d where
  toFun := Sum.elim (fun _ => j) (keepRow j)
  invFun k := if k = j then Sum.inl () else Sum.inr (collapseRow j h k)
  left_inv a := by rcases a with u | k <;> simp [keep_ne, collapse_keep]
  right_inv k := by by_cases he : k = j <;> simp [he, keep_collapse]

theorem card_at_kept (j : Crossing d) (h : 1 < d.word.length) (P : Crossing d → Prop) :
    Nat.card {k // P k} = Nat.card {k : Crossing (eraseCrossing d j) // P (keepRow j k)} +
      if P j then 1 else 0 := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← (rowPartition j h).sum_comp (fun k => if P k then (1 : ℕ) else 0), Fintype.sum_sum_type,
    Fintype.sum_unique]
  rw [add_comm]
  rfl

def faceResEquiv (j : Crossing d) (h : 1 < d.word.length) (r : Bool) :
    {s : Resolution d // s j = r} ≃ Resolution (eraseCrossing d j) where
  toFun s := restrictResolution s.val
  invFun t := ⟨insertResolution j h r t, by simp [insertResolution]⟩
  left_inv s := Subtype.ext (by simpa only [← s.property] using insert_restrict j h s.val)
  right_inv := restrict_insert j h r

private def faceSigma (j : Crossing d) (r : Bool) :
    Face j r ≃ (s : {s : Resolution d // s j = r}) × (Circle s.val → Bool) where
  toFun a := ⟨⟨a.val.1, a.property⟩, a.val.2⟩
  invFun a := ⟨⟨a.1.val, a.2⟩, a.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex the vertical face of the enhanced cube by the enhanced resolutions
of the diagram with the crossing deleted. -/
def eraseEnhancement (j : Crossing d) (h : 1 < d.word.length) :
    Face j (oriented d j) ≃ Enhancement (eraseCrossing d j) :=
  (faceSigma j _).trans ((faceResEquiv j h _).sigmaCongr (fun s =>
    (smoothingCircles j h s.val s.property).arrowCongr (Equiv.refl Bool)))

theorem eraseEnhancement_fst (j : Crossing d) (h : 1 < d.word.length)
    (a : Face j (oriented d j)) :
    (eraseEnhancement j h a).1 = restrictResolution a.val.1 := rfl

theorem eraseEnhancement_label (j : Crossing d) (h : 1 < d.word.length)
    (a : Face j (oriented d j)) (p : Node d) :
    (eraseEnhancement j h a).2 (circleOf _ (collapseNode j h p)) = a.val.2 (circleOf _ p) := by
  let e := smoothingCircles j h a.val.1 a.property
  change a.val.2 (e.symm (e (circleOf _ p))) = _
  rw [e.symm_apply_apply]

theorem erase_xCount (j : Crossing d) (h : 1 < d.word.length) (a : Face j (oriented d j)) :
    xCount (eraseEnhancement j h a) = xCount a.val := by
  let e := smoothingCircles j h a.val.1 a.property
  exact Nat.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))

theorem erase_ones (j : Crossing d) (h : 1 < d.word.length) (s : Resolution d) :
    ones s = ones (restrictResolution (j := j) s) + (s j).toNat := by
  have hh := card_at_kept j h (fun k => s k = true)
  cases hs : s j <;> simpa only [ones, restrictResolution, hs, Bool.false_eq_true,
    ite_false, ite_true, Bool.toNat_false, Bool.toNat_true] using hh

theorem countP_at_erase (w : List ℤ) (j : Fin w.length) (p : ℤ → Bool) :
    w.countP p = (w.eraseIdx j.val).countP p + (p w[j.val]).toNat := by
  have he := congrArg (List.countP p) (List.take_append_drop j.val w)
  rw [List.drop_eq_getElem_cons j.isLt, List.countP_append, List.countP_cons] at he
  rw [List.eraseIdx_eq_take_drop_succ, List.countP_append]
  cases hp : p w[j.val] <;> simp [hp] at he ⊢ <;> omega

theorem erase_homDegree (j : Crossing d) (h : 1 < d.word.length) (a : Face j (oriented d j)) :
    homDegree (eraseEnhancement j h a) = homDegree a.val := by
  have ho := erase_ones j h a.val.1
  rw [a.property] at ho
  have hc := countP_at_erase d.word j (· < 0)
  change _ = (eraseCrossing d j).word.countP (· < 0) + (oriented d j).toNat at hc
  simp only [homDegree, eraseEnhancement_fst]
  omega

theorem erase_quantumDegree (hd : d.Valid) (j : Crossing d) (h : 1 < d.word.length)
    (a : Face j (oriented d j)) : quantumDegree (eraseEnhancement j h a) = faceQuantumDegree a := by
  have hn := countP_at_erase d.word j (· < 0)
  have hp := countP_at_erase d.word j (· > 0)
  have ho := erase_ones j h a.val.1
  have hc := Nat.card_congr (smoothingCircles j h a.val.1 a.property)
  have hz : d.word[j] ≠ 0 := Int.natAbs_ne_zero.mp (Nat.ne_of_gt (hd.2 _ (List.getElem_mem _)).1)
  change _ = (eraseCrossing d j).word.countP (· < 0) + _ at hn
  change _ = (eraseCrossing d j).word.countP (· > 0) + _ at hp
  rw [a.property] at ho
  rw [faceQuantumDegree, quantumDegree, quantumDegree, erase_xCount]
  change Nat.card (Circle a.val.1) = Nat.card (Circle (eraseEnhancement j h a).1) at hc
  simp only [eraseEnhancement_fst] at hc ⊢
  rw [← hc]
  simp only [oriented, show d.word[j] = d.word[j.val] from rfl] at hn hp ho hz ⊢
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · simp [hneg, hneg.not_gt] at ho hp hn ⊢
    omega
  · simp [hpos, hpos.not_gt] at ho hp hn ⊢
    omega

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
