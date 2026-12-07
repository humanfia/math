import Submission.Lib.GridBridgeMovies.StationaryFold

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Function Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams
open Submission.Lib.GridBridgeMovies Submission.Lib.GridBridgeMovies.Bands

variable {C R : Type*} (D : Incidence C R)

private theorem owner_pair_injective : Injective (fun m : Track C => (m.1,Fold.owner D m)) := by
  rintro ⟨c,b⟩ ⟨d,s⟩ h
  obtain rfl : c=d := congrArg Prod.fst h
  have other := congrArg Prod.snd h
  cases b <;> cases s
  · rfl
  · exact ((D.separate c) other.symm).elim
  · exact ((D.separate c) other).elim
  · rfl

private theorem stationary_regular (x : C → ℝ) (y : R → ℝ) (hx : Injective x) (hy : Injective y) (k : ℕ) :
    Regular D (k := k) (fun _ m => x m.1) (fun _ m => y (Fold.owner D m)) := by
  have own (r : R) (s : Bool) : Fold.owner D (topTrack D r s) = r := (D.markRow s).apply_symm_apply r
  have identical (a b : ℝ) (ne : a≠b) : agree a b a b := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact .inl ⟨lt,lt⟩
    · exact .inr ⟨gt,gt⟩
  refine ⟨fun _ => rfl,?_,?_,?_,?_,?_⟩
  · intro m
    exact congrArg y (own _ _)
  · intro c d ne tie
    exact (ne (hx tie)).elim
  · intro r s ne tie
    simp only [own] at tie
    exact (ne (hy tie)).elim
  · intro j m n ne tie
    exact .inr (identical _ _ (fun e => ne (owner_pair_injective D (Prod.ext (hx tie) (hy e)))))
  · intro j m n ne tie
    exact .inr (identical _ _ (fun e => ne (owner_pair_injective D (Prod.ext (hx e) (hy tie)))))

/-- On a stationary marked grid with strictly ordered physical axes, every
resolution of equal scores in the folded bands gives an equivalent grid. -/
theorem stationary_fold_of_ranks {N P : ℕ+} (c : C ≃ Fin N.val) (r : R ≃ Fin N.val)
    {x : C → ℝ} {y : R → ℝ} (hx : Injective x) (hy : Injective y) (cx : Refines x c) (ry : Refines y r)
    (k : ℕ) (d : BandAxis C C k ≃ Fin P.val) (s : BandAxis R C k ≃ Fin P.val)
    (hd : Refines (Fold.stationaryX x k) d) (hs : Refines (Fold.stationaryY D y k) s) :
    Relation.EqvGen Move (D.grid c r) ((diagram D k).grid d s) := by
  obtain ⟨L,ec,er,rec,rer,path⟩ := stationary_fold D c r cx ry k
  obtain rfl : L=P := by simpa using Fintype.card_congr (ec.symm.trans d)
  let X : Values C k := fun _ m => x m.1
  let Y : Values C k := fun _ m => y (Fold.owner D m)
  have rootX : xScore X = Fold.stationaryX x k := by
    funext a; cases a <;> rfl
  have rootY : yScore D Y = Fold.stationaryY D y k := by
    funext a
    rcases a with q|⟨j,m⟩
    · change key k (y (D.markRow true ((D.markRow true).symm q))) = _
      rw [Equiv.apply_symm_apply]; rfl
    · rfl
  have reg : Regular D X Y := stationary_regular D x y hx hy k
  have colTies := reg.columns D L
  have rowTies := reg.rows D L
  rw [rootX,rootY] at colTies rowTies
  exact .trans _ _ _ path ((diagram D k).moves_of_common_scores _ _ colTies rowTies rec hd rer hs)

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
