import Submission.TerminalCanonicalExterior

open scoped symmDiff

namespace Submission.TerminalPlaquette

open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorPfaffian Submission.ExteriorWord
open Submission.Helpers Submission.TerminalCanonicalExterior
open Submission.TerminalFaceCheck Submission.TerminalMatchingExterior
open Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

private theorem finFour_filter_card_bool :
    ∀ f : Fin 4 → Bool,
      (Finset.univ.filter fun d => f d).card =
        (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat := by
  decide

def faceBondSet (p : IsingSite L) : Finset (IsingBond L) :=
  {faceLatticeBond p 0, faceLatticeBond p 1,
    faceLatticeBond p 2, faceLatticeBond p 3}

theorem faceTerminalMap_faceBond_start
    (p : IsingSite L) (e : Fin 4) :
    faceTerminalMap p (faceBond e).1 =
      terminalBondStart (faceLatticeBond p e) := by
  fin_cases e <;>
    simp [faceTerminalMap, faceCorner, faceBond, faceLatticeBond,
      terminalBondStart, rightNeighbour, upNeighbour]

theorem faceTerminalMap_faceBond_end
    (p : IsingSite L) (e : Fin 4) :
    faceTerminalMap p (faceBond e).2 =
      terminalBondEnd (faceLatticeBond p e) := by
  fin_cases e <;>
    simp [faceTerminalMap, faceCorner, faceBond, faceLatticeBond,
      terminalBondEnd, rightNeighbour, upNeighbour]

theorem faceIncidence_consistent
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    faceConsistent (faceIncidence A p) := by
  intro e
  fin_cases e <;>
    simp [faceIncidence, faceCorner, faceBond,
      directionSelected, directionBond, faceLatticeBond,
      rightNeighbour, upNeighbour] <;> congr

theorem faceIncidence_even
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (p : IsingSite L) :
    evenAtCorners (faceIncidence A p) := by
  intro c
  have h := hA (faceCorner p c)
  rw [incidenceCount_eq_directionSelected] at h
  change Even ((Finset.univ.filter fun d : Fin 4 =>
    directionSelected A (faceCorner p c) d).card)
  rw [finFour_filter_card_bool]
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem evenAtCorners_toggleFace_canonical :
    ∀ v : Fin 8 → Bool,
      evenAtCorners (toggleFace (canonicalFaceState v)) := by
  decide

theorem evenAtCorners_toggleFace
    (s : FaceTerminal → Bool)
    (hconsistent : faceConsistent s) (heven : evenAtCorners s) :
    evenAtCorners (toggleFace s) := by
  rw [faceState_eq_canonical s hconsistent heven]
  exact evenAtCorners_toggleFace_canonical (faceParameters s)

theorem faceIncidence_symmDiff
    (A : Finset (IsingBond L)) (p : IsingSite L) (hL : 2 ≤ L) :
    faceIncidence (A ∆ faceBondSet p) p =
      toggleFace (faceIncidence A p) := by
  funext x
  have hone : (1 : ZMod L) ≠ 0 := by
    intro hz
    have : L = 1 := ZMod.one_eq_zero_iff.mp hz
    omega
  have hadd (z : ZMod L) : z + 1 ≠ z := by
    intro hz
    apply hone
    calc
      (1 : ZMod L) = (z + 1) - z := by ring
      _ = 0 := by rw [hz]; ring
  have hsub (z : ZMod L) : z - 1 ≠ z := by
    intro hz
    apply hone
    calc
      (1 : ZMod L) = z - (z - 1) := by ring
      _ = 0 := by rw [hz]; ring
  have hfstAdd (x y y' : ZMod L) : (x + 1, y') ≠ (x, y) := by
    intro h
    exact hadd x (congrArg Prod.fst h)
  have hfstSub (x y y' : ZMod L) : (x - 1, y') ≠ (x, y) := by
    intro h
    exact hsub x (congrArg Prod.fst h)
  have hsndAdd (x x' y : ZMod L) : (x', y + 1) ≠ (x, y) := by
    intro h
    exact hadd y (congrArg Prod.snd h)
  have hsndSub (x x' y : ZMod L) : (x', y - 1) ≠ (x, y) := by
    intro h
    exact hsub y (congrArg Prod.snd h)
  rcases x with ⟨c, d⟩
  fin_cases c <;> fin_cases d <;>
    simp [faceIncidence, faceCorner, directionSelected, directionBond,
      faceBondSet, faceLatticeBond, toggleFace, isFaceTerminal,
      faceBond, Finset.mem_symmDiff, rightNeighbour, upNeighbour,
      hone, hadd, hsub, hfstAdd, hfstSub, hsndAdd, hsndSub] <;> congr

theorem map_localWord_faceIncidence
    (A : Finset (IsingBond L)) (p : IsingSite L) (c : Corner)
    (heven : evenAtCorners (faceIncidence A p)) :
    (localWord (faceIncidence A p) c).map (faceTerminalMap p) =
      siteMatchingWord A (faceCorner p c) := by
  have hc := heven c
  change Even ((Finset.univ.filter fun d : Fin 4 =>
    directionSelected A (faceCorner p c) d).card) at hc
  rw [finFour_filter_card_bool] at hc
  generalize h0 :
      directionSelected A (faceCorner p c) 0 = b0 at hc ⊢
  generalize h1 :
      directionSelected A (faceCorner p c) 1 = b1 at hc ⊢
  generalize h2 :
      directionSelected A (faceCorner p c) 2 = b2 at hc ⊢
  generalize h3 :
      directionSelected A (faceCorner p c) 3 = b3 at hc ⊢
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [localWord, siteMatchingWord, faceIncidence,
      faceTerminalMap, h0, h1, h2, h3] at hc ⊢
  all_goals rcases hc with ⟨k, hk⟩
  all_goals omega

noncomputable def plaquetteMatchingExterior
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    ExteriorAlgebra ℝ (Coordinate (Terminal L)) :=
  wedgeWord (coordinateBasis ∘ faceTerminalMap p)
    (faceMatchingWord (faceIncidence A p))

theorem plaquetteMatchingExterior_toggle
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (p : IsingSite L) (hL : 2 ≤ L) :
    plaquetteMatchingExterior A p =
      plaquetteMatchingExterior (A ∆ faceBondSet p) p := by
  rw [plaquetteMatchingExterior, plaquetteMatchingExterior,
    faceIncidence_symmDiff A p hL]
  exact wedgeWord_faceMatchingWord_toggle
    (coordinateBasis ∘ faceTerminalMap p)
    (faceIncidence A p)
    (faceIncidence_consistent A p)
    (faceIncidence_even A hA p)

end Submission.TerminalPlaquette
