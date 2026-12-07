import Submission.Obl.Piccirillo__leeRankStabilization.Image
import Submission.Obl.Piccirillo__leeRankStabilization.Edges

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue countTrue_reindex)
open scoped Classical
noncomputable section
variable {d : Diagram}

def closedStates (h : 0 < d.word.length) : State d ≃ Enhancement d :=
  Equiv.sigmaCongrRight fun s => (closedCircles h s).arrowCongr (Equiv.refl Bool)

theorem closed_label (h : 0 < d.word.length) (a : State d) (p : CutNode d) :
    (closedStates h a).2 (circleOf a.1 (closeNode h p)) = a.2 (cut a.1 p) :=
  congrArg a.2 ((closedCircles h a.1).symm_apply_apply (cut a.1 p))

theorem clear_close (h : 0 < d.word.length) (j : Crossing d) (s : Resolution d) (p : CutNode d) :
    Clear j s (closeNode h p) ↔ Away j s p := by
  have hh (q : CutNode d) : circleOf s (closeNode h p) ≠ circleOf s (closeNode h q) ↔
      cut s p ≠ cut s q := by
    exact (closedCircles h s).injective.ne_iff (x := cut s p) (y := cut s q)
  constructor
  · intro f q hq; exact (hh q).mp (f _ (incident_close h hq))
  · intro f u hu
    obtain ⟨q,hq,rfl⟩ := lift_incident h hu
    exact (hh q).mpr (f q hq)

theorem closed_entry (h : 0 < d.word.length) (a z : State d) :
    coefficient (closedStates h a) (closedStates h z) = entry a z := by
  have hn (a : State d) : xCount (closedStates h a) = countTrue a.2 :=
    countTrue_reindex (closedCircles h a.1).symm a.2
  delta coefficient entry
  apply Finset.sum_congr rfl
  intro j _
  apply if_congr _ rfl rfl
  apply and_congr_right
  intro _
  change (Agrees j (closedStates h a) (closedStates h z) ∧
    parityTest (Nat.card (Circle a.1)) (Nat.card (Circle z.1)) _ _) ↔ Outside j a z ∧ _
  rw [hn,hn,← Nat.card_congr (closedCircles h a.1),← Nat.card_congr (closedCircles h z.1)]
  apply and_congr_left
  intro _
  constructor
  · intro f p hp
    exact (closed_label h a p).symm.trans ((f (closeNode h p) ((clear_close h j a.1 p).mpr hp)).trans
      (closed_label h z p))
  · intro f p hp
    obtain ⟨i,k⟩ := p
    have he : closeNode h (reopenNode (i,k)) = (i,k) := Prod.ext (closeLevel_cast h i) rfl
    rw [← he] at hp ⊢
    exact (closed_label h a _).trans ((f _ ((clear_close h j a.1 _).mp hp)).trans (closed_label h z _).symm)

theorem cube_ext {I : Type} {X Y : Cube I} (h : ∀ a, X.hom a = Y.hom a)
    (q : ∀ a, X.quant a = Y.quant a) (D : ∀ a z, X.D a z = Y.D a z)
    (R : ∀ o a, X.R o a = Y.R o a) : X = Y := by
  cases X; cases Y
  congr
  · exact funext h
  · exact funext q
  · exact funext fun a => funext (D a)
  · exact funext fun o => funext (R o)

theorem cut_closed (h : 0 < d.word.length) : (fullData d h).pull (closedStates h) = cutData d := by
  apply cube_ext
  · intro a; rfl
  · intro a
    have hn : xCount (closedStates h a) = countTrue a.2 := countTrue_reindex (closedCircles h a.1).symm a.2
    change (Nat.card (Circle a.1) : ℤ) - 2 * xCount (closedStates h a) + _ + _ - _ = _
    rw [← Nat.card_congr (closedCircles h a.1),hn]; rfl
  · exact closed_entry h
  · intro o a
    change (if a.1 = oriented d then character o _ else 0) = _
    delta cutData row
    dsimp only
    congr 2

def emptyData (n : ℕ) : Cube (Fin n → Bool) :=
  ⟨fun _ => 0,emptyQ n,fun _ _ => 0,character⟩

def emptyStates (h : d.word.length = 0) : State d ≃ (Fin d.strands → Bool) :=
  let e := Equiv.sigmaEquivProdOfEquiv (fun s : Resolution d => (emptyCircles h s).arrowCongr (Equiv.refl Bool))
  have sempty : IsEmpty (Crossing d) := ⟨fun j => by have := j.isLt; omega⟩
  let _ : Unique (Resolution d) := inferInstance
  e.trans (Equiv.uniqueProd _ _)

theorem cut_empty (h : d.word.length = 0) : (emptyData d.strands).pull (emptyStates h) = cutData d := by
  let _ : IsEmpty (Crossing d) := ⟨fun j => by have := j.isLt; omega⟩
  have hw : d.word = [] := List.length_eq_zero_iff.mp h
  have ho (s : Resolution d) : ones s = 0 := Nat.card_of_isEmpty
  apply cube_ext
  · intro a
    change 0 = (ones a.1 : ℤ) - _
    simp [ho,hw]
  · intro a
    have hc := Nat.card_congr (emptyCircles h a.1)
    have hn := countTrue_reindex (emptyCircles h a.1).symm a.2
    change (d.strands : ℤ) - 2 * (countTrue (fun i => a.2 ((emptyCircles h a.1).symm i)) : ℤ) = q a
    rw [hn]
    simp [q,hc,ho,hw]
  · intro a z; change 0 = entry a z; simp [entry]
  · intro o a
    change character o (fun i => a.2 ((emptyCircles h a.1).symm i)) = row o a
    delta row
    rw [ite_eq_left (Subsingleton.elim a.1 (oriented d))]; rfl

local instance (d : Diagram) : Fintype (Enhancement d) := Fintype.ofFinite _
local instance (d : Diagram) : Fintype (State d) := Fintype.ofFinite _

theorem mem_cut (d : Diagram) (u : Bool) (k : ℤ) (y : Bool → ℚ) :
    y ∈ reached d u k ↔ (cutData d).Realizes u k y := by
  by_cases h : 0 < d.word.length
  · rw [mem_nonempty h,← cut_closed h,Cube.realizes_pull]
  have hn : d.word.length = 0 := by omega
  rw [reached,dite_eq_right h,mem_filteredSpace (emptyQ d.strands) (fun o l => character o l) ⊤ u k y,← cut_empty hn,Cube.realizes_pull]
  constructor
  · rintro ⟨x,_,hs,hy⟩
    refine ⟨x,fun a ha => ⟨rfl,hs a ha⟩,fun z => ?_,funext hy⟩
    cases u <;> simp [Cube.diff,emptyData,coeffAt]
  · rintro ⟨x,hs,_,hy⟩
    exact ⟨x,trivial,fun a ha => (hs a ha).2,congrFun hy⟩

end
end Submission.Obl.Piccirillo__leeRankStabilization
