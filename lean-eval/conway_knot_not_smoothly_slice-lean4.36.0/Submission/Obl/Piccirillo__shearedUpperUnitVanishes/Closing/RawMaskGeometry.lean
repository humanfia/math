-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/RawMaskGeometry.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskCoordinates
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskClosing

open Submission.Lib.BraidLee
open RawDiskChart CompanionFrontiers DiskMatchingData ResolutionGluing Closing PortColors

theorem end_codes : ∀ r, (codes r 31).toList = terminalCodes := by decide +kernel

theorem known_word (r : Bool) (k : Fin (codes r 31).size) :
    (codes r 31).getD k.val 0 ∈ terminalCodes := by
  rw [← end_codes r]
  simp [Array.getD_eq_getD_getElem?]

variable {s : Resolution braid} {r : Bool} {w v : ℕ}

theorem terminalMate_partner (C : Chart s r 31 w) (k : Fin 12) :
    terminalMate C k = PortColors.partner w k := by
  apply Fin.ext
  rw [terminalMate_val]
  change PackedDiskMatching.digit w k.val = PackedDiskMatching.digit w k.val % 12
  exact (Nat.mod_eq_of_lt ((terminalMate_val C k).symm ▸ (terminalMate C k).isLt)).symm

variable (L : Chart s false 31 w) (R : Chart s true 31 v)
  (H : Specification (edges 12 [w,v]) (circles 12 [w,v]) id)

private abbrev Matched (w v : ℕ) := Quot (fun i j => (i,j) ∈ edges 12 [w,v])

private theorem mate_edge (m : ℕ) (mem : m ∈ [w,v]) (k : Fin 12) :
    (Quot.mk _ (PortColors.partner m k) : Matched w v) = Quot.mk _ k := by
  apply Eq.symm
  apply Quot.sound
  unfold edges
  exact List.mem_flatMap.mpr ⟨m,mem,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩⟩

private theorem matching_respects (i j : Fin 12) (e : PortJoin (seamOwner L) (seamOwner R) i j) :
    (Quot.mk _ i : Matched w v) = Quot.mk _ j := by
  rcases e with e | e
  · exact constant_on_owner L (Quot.mk _) (fun k => (congrArg (Quot.mk _) (terminalMate_partner L k)).trans
      (mate_edge w (by simp) k)) e
  · exact constant_on_owner R (Quot.mk _) (fun k => (congrArg (Quot.mk _) (terminalMate_partner R k)).trans
      (mate_edge v (by simp) k)) e

private theorem mate_class (m : ℕ) (mem : m ∈ [w,v]) (k : Fin 12) :
    (Quot.mk _ (PortColors.partner m k) : Overlay L R) = Quot.mk _ k := by
  rcases List.mem_cons.mp mem with h | h
  · subst m
    rw [← terminalMate_partner L]
    exact Quot.sound (r := PortJoin (seamOwner L) (seamOwner R)) (Or.inl (owner_terminalMate L k))
  · have e : m = v := by simpa using h
    subst m
    rw [← terminalMate_partner R]
    exact Quot.sound (r := PortJoin (seamOwner L) (seamOwner R)) (Or.inr (owner_terminalMate R k))

private def matchingQuotient : Overlay L R ≃ Matched w v where
  toFun := Quot.lift (Quot.mk _) (matching_respects L R)
  invFun := Quot.lift (Quot.mk _) (by
    intro i j e
    rcases List.mem_flatMap.mp e with ⟨m,hm,em⟩
    rcases List.mem_map.mp em with ⟨k,_,ek⟩
    cases ek
    exact (mate_class L R m hm _).symm)
  left_inv z := by induction z using Quot.ind with | _ => rfl
  right_inv z := by induction z using Quot.ind with | _ => rfl

/-- The alternating quotient of the frozen braid's seam has exactly the
component order used to index the Fourier matrix and its terminal masks. -/
def orderedOverlay : Overlay L R ≃ Fin (circles 12 [w,v]).length :=
  (matchingQuotient L R).trans H.quotient

theorem ordered_port (k : Fin 12) : orderedOverlay L R H (Quot.mk _ k) = H.owner k := rfl

noncomputable def numberedCircles : Circle s ≃ Fin L.closed ⊕ Fin R.closed ⊕ Fin (circles 12 [w,v]).length :=
  (layout L R).trans ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (orderedOverlay L R H)))

theorem numbered_port (k : Fin 12) :
    numberedCircles L R H (circleOf s (braidWires.repr (CompanionCut.seam k))) = .inr (.inr (H.owner k)) := by
  rw [← seamCircle_repr]
  change Sum.map id (Sum.map id (orderedOverlay L R H)) (layout L R (seamCircle s k)) = _
  rw [layout_port]
  rfl

theorem chart_color (u : Overlay L R → Bool) (j : Fin (circles 12 [w,v]).length) :
    H.chart ⟨fun i => u (Quot.mk _ i),(edge_iff [w,v] (fun i : Fin 12 => u (Quot.mk _ i))).mpr
      (fun m hm i => congrArg u (mate_class L R m hm i))⟩ j = u ((orderedOverlay L R H).symm j) := rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskClosing
