import Submission.TerminalCoefficientScaling
import Submission.TerminalFaceCheck

open scoped BigOperators

namespace Submission.TerminalMatchingExterior

open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCenter Submission.ExteriorPfaffian
open Submission.Helpers Submission.TerminalCentralForm
open Submission.TerminalCentralPfaffian Submission.TerminalFaceCheck
open Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

/-- The lattice bond incident to a terminal direction. -/
def directionBond (p : IsingSite L) : Fin 4 → IsingBond L
  | ⟨0, _⟩ => Sum.inl p
  | ⟨1, _⟩ => Sum.inr p
  | ⟨2, _⟩ => Sum.inl (p.1 - 1, p.2)
  | ⟨3, _⟩ => Sum.inr (p.1, p.2 - 1)

def directionSelected
    (A : Finset (IsingBond L)) (p : IsingSite L) (d : Fin 4) : Bool :=
  decide (directionBond p d ∈ A)

/-- The unique local exterior factor left after the selected external
terminals have been occupied. -/
noncomputable def localComplementFactor
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    CentralExterior (Terminal L) :=
  match directionSelected A p 0, directionSelected A p 1,
      directionSelected A p 2, directionSelected A p 3 with
  | false, false, false, false => centralSiteTopWedge p
  | true, true, false, false => centralEdgeWedge (p, 2) (p, 3)
  | true, false, true, false => centralEdgeWedge (p, 1) (p, 3)
  | true, false, false, true => centralEdgeWedge (p, 1) (p, 2)
  | false, true, true, false => centralEdgeWedge (p, 0) (p, 3)
  | false, true, false, true => centralEdgeWedge (p, 0) (p, 2)
  | false, false, true, true => centralEdgeWedge (p, 0) (p, 1)
  | true, true, true, true => 1
  | _, _, _, _ => 0

noncomputable def externalMatchingFactor
    (A : Finset (IsingBond L)) :
    CentralExterior (Terminal L) :=
  ∏ e ∈ A, centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)

noncomputable def matchingExterior
    (A : Finset (IsingBond L)) :
    CentralExterior (Terminal L) :=
  (∏ p : IsingSite L, localComplementFactor A p) *
    externalMatchingFactor A

noncomputable def matchingCoefficient
    (A : Finset (IsingBond L)) : ℝ :=
  centralTopCoefficient (matchingExterior A)

/-- Corners of the plaquette whose southwest corner is `p`, ordered
southwest, southeast, northwest, northeast. -/
def faceCorner (p : IsingSite L) : Corner → IsingSite L
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => rightNeighbour p
  | ⟨2, _⟩ => upNeighbour p
  | ⟨3, _⟩ => upNeighbour (rightNeighbour p)

def faceTerminalMap (p : IsingSite L) :
    FaceTerminal → Terminal L :=
  fun x => (faceCorner p x.1, x.2)

/-- Boundary bonds of a plaquette in the same order and orientation as
`TerminalFaceCheck.faceBond`. -/
def faceLatticeBond (p : IsingSite L) : Fin 4 → IsingBond L
  | ⟨0, _⟩ => Sum.inl p
  | ⟨1, _⟩ => Sum.inr (rightNeighbour p)
  | ⟨2, _⟩ => Sum.inl (upNeighbour p)
  | ⟨3, _⟩ => Sum.inr p

def faceIncidence
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    FaceTerminal → Bool :=
  fun x => directionSelected A (faceCorner p x.1) x.2

@[simp]
theorem faceTerminalMap_apply
    (p : IsingSite L) (c : Corner) (d : Direction) :
    faceTerminalMap p (c, d) = (faceCorner p c, d) := rfl

theorem startFilter_card_le_two
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    (A.filter fun e => bondStart e = p).card ≤ 2 := by
  classical
  apply le_trans
    (Finset.card_le_card
      (t := {(Sum.inl p : IsingBond L), Sum.inr p}) ?_)
    (by simp)
  intro e he
  simp only [Finset.mem_filter] at he
  rcases he with ⟨_, he⟩
  rcases e with e | e
  · have hep : e = p := by simpa [bondStart] using he
    subst e
    simp
  · have hep : e = p := by simpa [bondStart] using he
    subst e
    simp

theorem endFilter_card_le_two
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    (A.filter fun e => bondEnd e = p).card ≤ 2 := by
  classical
  let west : IsingSite L := (p.1 - 1, p.2)
  let south : IsingSite L := (p.1, p.2 - 1)
  refine le_trans
    (Finset.card_le_card
      (t := {Sum.inl west, Sum.inr south}) ?_)
    (by simp [west, south])
  intro e he
  simp only [Finset.mem_filter] at he
  rcases he with ⟨_, he⟩
  rcases e with q | q
  · have hq : q = west := by
      apply Prod.ext
      · have hx := congrArg Prod.fst he
        dsimp [bondEnd, rightNeighbour, west] at hx ⊢
        linear_combination hx
      · simpa [bondEnd, rightNeighbour, west] using
          congrArg Prod.snd he
    subst q
    simp
  · have hq : q = south := by
      apply Prod.ext
      · simpa [bondEnd, upNeighbour, south] using
          congrArg Prod.fst he
      · have hy := congrArg Prod.snd he
        dsimp [bondEnd, upNeighbour, south] at hy ⊢
        linear_combination hy
    subst q
    simp

theorem incidenceCount_le_four
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    incidenceCount A p ≤ 4 := by
  rw [incidenceCount]
  have hstart := startFilter_card_le_two A p
  have hend := endFilter_card_le_two A p
  omega

theorem rightNeighbour_eq_iff
    (q p : IsingSite L) :
    rightNeighbour q = p ↔ q = (p.1 - 1, p.2) := by
  constructor
  · intro h
    apply Prod.ext
    · have hx := congrArg Prod.fst h
      dsimp [rightNeighbour] at hx ⊢
      linear_combination hx
    · simpa [rightNeighbour] using congrArg Prod.snd h
  · rintro rfl
    simp [rightNeighbour]

theorem upNeighbour_eq_iff
    (q p : IsingSite L) :
    upNeighbour q = p ↔ q = (p.1, p.2 - 1) := by
  constructor
  · intro h
    apply Prod.ext
    · simpa [upNeighbour] using congrArg Prod.fst h
    · have hy := congrArg Prod.snd h
      dsimp [upNeighbour] at hy ⊢
      linear_combination hy
  · rintro rfl
    simp [upNeighbour]

theorem incidenceCount_eq_directionSelected
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    incidenceCount A p =
      (directionSelected A p 0).toNat +
      (directionSelected A p 1).toNat +
      (directionSelected A p 2).toNat +
      (directionSelected A p 3).toNat := by
  classical
  have hstart :
      A.filter (fun e => bondStart e = p) =
        A ∩ {Sum.inl p, Sum.inr p} := by
    ext e
    rcases e with q | q <;> simp only [Finset.mem_filter, Finset.mem_inter] <;> simp [bondStart]
  have hend :
      A.filter (fun e => bondEnd e = p) =
        A ∩
          {Sum.inl (p.1 - 1, p.2),
            Sum.inr (p.1, p.2 - 1)} := by
    ext e
    rcases e with q | q <;> simp only [Finset.mem_filter, Finset.mem_inter] <;>
      simp [bondEnd, rightNeighbour_eq_iff, upNeighbour_eq_iff]
  rw [incidenceCount, hstart, hend]
  by_cases h0 : Sum.inl p ∈ A <;>
    by_cases h1 : Sum.inr p ∈ A <;>
      by_cases h2 : Sum.inl (p.1 - 1, p.2) ∈ A <;>
        by_cases h3 : Sum.inr (p.1, p.2 - 1) ∈ A <;>
          simp [directionSelected, directionBond, h0, h1, h2, h3]

theorem directionBond_has_terminal
    (p : IsingSite L) (d : Fin 4) :
    terminalBondStart (directionBond p d) = (p, d) ∨
      terminalBondEnd (directionBond p d) = (p, d) := by
  fin_cases d <;>
    simp [directionBond, terminalBondStart, terminalBondEnd,
      rightNeighbour, upNeighbour]

theorem sum_incidenceCount
    (A : Finset (IsingBond L)) :
    ∑ p : IsingSite L, incidenceCount A p = 2 * A.card := by
  classical
  have hstart :
      A.card = ∑ p : IsingSite L,
        (A.filter fun e => bondStart e = p).card := by
    simpa using
      (Finset.card_eq_sum_card_fiberwise
        (s := A) (t := Finset.univ) (f := bondStart)
        (fun _ _ => Finset.mem_univ _))
  have hend :
      A.card = ∑ p : IsingSite L,
        (A.filter fun e => bondEnd e = p).card := by
    simpa using
      (Finset.card_eq_sum_card_fiberwise
        (s := A) (t := Finset.univ) (f := bondEnd)
        (fun _ _ => Finset.mem_univ _))
  simp only [incidenceCount, Finset.sum_add_distrib]
  omega

end Submission.TerminalMatchingExterior
