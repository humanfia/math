import Submission.Lib.LeeMovieRank
import Submission.Obl.Piccirillo__leeRankUnusedStrand.BirthCircles
import Submission.Lib.LeeSaddles.LocalForm

namespace Submission.Obl.Piccirillo__leeRankStabilization

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
noncomputable section
open scoped Classical

/-- Cut the braid at its closing seam. Even the empty braid has a level at the cut. -/
abbrev Level (d : Diagram) := Fin (d.word.length + 1)
abbrev CutNode (d : Diagram) := Level d × Fin d.strands

variable {d : Diagram}

inductive CutEdge (s : Resolution d) : CutNode d → CutNode d → Prop where
  | through (j : Crossing d) (k : Fin d.strands)
      (h : s j = oriented d j ∨ ¬ atCrossing j k) : CutEdge s (j.castSucc,k) (j.succ,k)
  | across (j : Crossing d) (k l : Fin d.strands) (h : s j ≠ oriented d j)
      (hk : k.val + 1 = d.word[j].natAbs) (hl : l.val = d.word[j].natAbs)
      (i : Level d) (hi : i = j.castSucc ∨ i = j.succ) : CutEdge s (i,k) (i,l)
  | seam (k : Fin d.strands) : CutEdge s (Fin.last _,k) (0,k)

abbrev CutCircle {d : Diagram} (s : Resolution d) := Quot (CutEdge s)
def cut (s : Resolution d) (p : CutNode d) : CutCircle s := Quot.mk _ p

theorem cut_seam (s : Resolution d) (k : Fin d.strands) :
    cut s (Fin.last _,k) = cut s (0,k) := Quot.sound (.seam k)

def closeLevel (h : 0 < d.word.length) (i : Level d) : Crossing d :=
  ⟨i.val % d.word.length, Nat.mod_lt _ h⟩

@[simp] theorem closeLevel_cast (h : 0 < d.word.length) (j : Crossing d) :
    closeLevel h j.castSucc = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

@[simp] theorem closeLevel_zero (h : 0 < d.word.length) :
    closeLevel h 0 = ⟨0,h⟩ := Fin.ext (Nat.zero_mod _)

@[simp] theorem closeLevel_last (h : 0 < d.word.length) :
    closeLevel h (Fin.last _) = ⟨0,h⟩ := Fin.ext (Nat.mod_self _)

theorem cut_close (h : 0 < d.word.length) (s : Resolution d) (i : Level d) (k : Fin d.strands) :
    cut s ((closeLevel h i).castSucc,k) = cut s (i,k) := by
  induction i using Fin.lastCases with
  | last => rw [closeLevel_last, show (⟨0,h⟩ : Crossing d).castSucc = 0 from Fin.ext rfl]; exact (cut_seam s k).symm
  | cast j => rw [closeLevel_cast]

def closeNode (h : 0 < d.word.length) (p : CutNode d) : Node d := (closeLevel h p.1,p.2)

theorem close_edge (h : 0 < d.word.length) (s : Resolution d) {p q : CutNode d}
    (he : CutEdge s p q) : circleOf s (closeNode h p) = circleOf s (closeNode h q) := by
  cases he with
  | through j k hj =>
    apply Quot.sound
    exact ⟨j, Or.inl ⟨closeLevel_cast h j, rfl, rfl, hj⟩⟩
  | across j k l hv hk hl i hi =>
    apply Quot.sound
    refine ⟨j, Or.inr ⟨hv, hk, hl, ?_⟩⟩
    rcases hi with rfl | rfl
    · exact Or.inl ⟨closeLevel_cast h j, closeLevel_cast h j⟩
    · exact Or.inr ⟨rfl, rfl⟩
  | seam => simp [closeNode]

def reopenNode (p : Node d) : CutNode d := (p.1.castSucc,p.2)

theorem reopen_edge (h : 0 < d.word.length) (s : Resolution d) {p q : Node d}
    (he : joined s p q) : cut s (reopenNode p) = cut s (reopenNode q) := by
  rcases p with ⟨i,k⟩
  rcases q with ⟨t,l⟩
  obtain ⟨j, hj⟩ := he
  rcases hj with ⟨rfl, ht, rfl, hv⟩ | ⟨hv,hk,hl,⟨rfl,rfl⟩ | ⟨hi,ht⟩⟩
  · have ht' : t = closeLevel h i.succ := Fin.ext ht
    subst t
    exact (Quot.sound (.through i _ hv)).trans (cut_close h s i.succ _).symm
  · exact Quot.sound (.across _ k l hv hk hl _ (Or.inl rfl))
  · have hi' : i = closeLevel h j.succ := Fin.ext hi
    have ht' : t = closeLevel h j.succ := Fin.ext ht
    subst i t
    exact (cut_close h s j.succ k).trans ((Quot.sound (.across j k l hv hk hl _ (Or.inr rfl))).trans
      (cut_close h s j.succ l).symm)

def closedCircles (h : 0 < d.word.length) (s : Resolution d) : CutCircle s ≃ Circle s where
  toFun := Quot.lift (fun p => circleOf s (closeNode h p)) (fun _ _ => close_edge h s)
  invFun := Quot.lift (fun p => cut s (reopenNode p)) (fun _ _ => reopen_edge h s)
  left_inv := by rintro ⟨i,k⟩; exact cut_close h s i k
  right_inv := by rintro ⟨j,k⟩; change circleOf s (closeLevel h j.castSucc,k) = _; rw [closeLevel_cast]; rfl

@[simp] theorem closedCircles_cut (h : 0 < d.word.length) (s : Resolution d) (p : CutNode d) :
    closedCircles h s (cut s p) = circleOf s (closeNode h p) := rfl

def emptyCircles (h : d.word.length = 0) (s : Resolution d) : CutCircle s ≃ Fin d.strands where
  toFun := Quot.lift Prod.snd (by
    intro p q he
    cases he with
    | through | seam => rfl
    | across j => have := j.isLt; omega)
  invFun k := cut s (0,k)
  left_inv := by
    rintro ⟨i,k⟩
    have hi : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    subst i
    rfl
  right_inv _ := rfl

/-- Incident nodes before identifying the two copies of the seam. -/
def cutIncident (j : Crossing d) (p : CutNode d) : Prop :=
  (p.1 = j.castSucc ∨ p.1 = j.succ) ∧ atCrossing j p.2

theorem incident_close (h : 0 < d.word.length) {j : Crossing d} {p : CutNode d}
    (hp : cutIncident j p) : incident j (closeNode h p) := by
  rcases hp with ⟨hi,hk⟩
  refine ⟨?_,hk⟩
  rcases hi with hi | hi
  · exact Or.inl (by change closeLevel h p.1 = _; rw [hi,closeLevel_cast])
  · exact Or.inr (by change (closeLevel h p.1).val = _; rw [hi]; rfl)

theorem lift_incident (h : 0 < d.word.length) {j : Crossing d} {p : Node d} (hp : incident j p) :
    ∃ q : CutNode d, cutIncident j q ∧ closeNode h q = p := by
  rcases p with ⟨i,k⟩
  rcases hp with ⟨hi | hi,hk⟩
  · exact ⟨(j.castSucc,k), ⟨Or.inl rfl,hk⟩, Prod.ext ((closeLevel_cast h j).trans hi.symm) rfl⟩
  · exact ⟨(j.succ,k), ⟨Or.inr rfl,hk⟩, Prod.ext (Fin.ext hi.symm) rfl⟩

end
end Submission.Obl.Piccirillo__leeRankStabilization
