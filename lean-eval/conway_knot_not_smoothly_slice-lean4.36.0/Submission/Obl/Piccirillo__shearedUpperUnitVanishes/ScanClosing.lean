-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ScanClosing.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ScanSamples
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReadSamples
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RawMaskGeometry

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open ColorBundle CompanionCut CompanionFrontiers CompanionDegrees DiskMatchingData RawDiskChart RawDiskClosing
open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain (diagram)
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open Submission.Obl.Piccirillo__leeKnotHomologyDimension
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteInside packetCircleFintype ColorBundle.fiberFinite ColorBundle.finiteGen

abbrev final := Closing.finalCharts 12 (Fin 0)

theorem effective : EffectiveWiring (Closing.closeWiring 12 (Fin 0)) where
  unique _ _ h _ := h
  outer _ _ _ _ := Subsingleton.elim _ _

abbrev AllPairs := ∀ {a b : ℕ}, a ∈ Closing.terminalCodes → b ∈ Closing.terminalCodes →
  Closing.PortColors.Specification (Closing.PortColors.edges 12 [a,b]) (Closing.circles 12 [a,b]) id

variable (s : Resolution braid)

abbrev endCode (r : Bool) (H : Valid r) := (codes r 31).getD (scan s r H 31).index.val 0

private theorem end_mate (r : Bool) (H : Valid r) :
    (fun k => (endPosition r).symm (((stages r H).raw 31).shape.mate (state s r H 31) (endPosition r k))) =
    Closing.PortColors.partner (endCode s r H) := by
  rw [matching]
  exact funext (terminalMate_partner (scan s r H 31).chart)

variable (HL : Valid false) (HR : Valid true) (allPairs : AllPairs)

abbrev finalCell := final (((stages false HL).raw 31).shape.mate (state s false HL 31))
  (((stages true HR).raw 31).shape.mate (state s true HR 31))

def sizes (a b : ℕ) := (Closing.circles 12 [a,b]).length

private def ReadPorts {m n : Fin 12 → Fin 12} (C : SeamChart (Closing.closeWiring 12 (Fin 0)) m n) : Prop :=
  ∃ p : Fin C.count → Fin 12, ∀ φ θ, (C.colors φ θ).val = θ.val ∘ p

include allPairs in
theorem final_properties :
    (finalCell s HL HR).count = sizes (endCode s false HL) (endCode s true HR) ∧
    ReadPorts (finalCell s HL HR) := by
  unfold finalCell
  have hl : ((stages false HL).raw 31).shape.mate (state s false HL 31) =
    Closing.PortColors.partner (n := 12) (endCode s false HL) := end_mate s false HL
  have hr : ((stages true HR).raw 31).shape.mate (state s true HR 31) =
    Closing.PortColors.partner (n := 12) (endCode s true HR) := end_mate s true HR
  rw [hl,hr]
  have wl := known_word false (scan s false HL 31).index
  have wr := known_word true (scan s true HR 31).index
  let V := allPairs wl wr
  unfold final Closing.finalCharts
  rw [Closing.finalChart_on _ _ _ (Closing.pack_known _ wl) (Closing.pack_known _ wr) V]
  exact ⟨rfl,⟨V.rep,fun _ _ => rfl⟩⟩

def shared (k : Fin 12) : Circle s := arcCircle s (seam k)

private theorem end_sample (r : Bool) (k : Fin 12) :
    boundary s r 31 (endPosition r k) = shared s k := congrArg (arcCircle s) (end_arc r k)

abbrev raw := closed final effective HL HR
abbrev frozen := resolution final effective HL HR

def closedSamples : (raw HL HR).Samples ((frozen HL HR).symm s)
    (RawWord.Samples.noBoundary (s := s)) (RawWord.Samples.whole s) := by
  rw [show RawWord.Samples.whole s = _ from funext (word_split s)]
  let h := (final_properties s HL HR allPairs).2
  exact RawWord.Samples.sew final effective (diskSamples s false HL 31) (diskSamples s true HR 31)
    RawWord.Samples.noBoundary (fun u => u ∘ shared s)
    (fun u => funext fun k => congrArg u (end_sample s false k).symm)
    (fun u => funext fun k => congrArg u (end_sample s true k).symm)
    (shared s ∘ h.choose) (fun u hfit => h.choose_spec _ ⟨u ∘ shared s,hfit⟩)

private theorem joint_card {B C E : Type} {G : Wiring B C E} (F : Charts G)
    (P : Pattern B) (Q : Pattern C) (p : P.State) (q : Q.State) :
    @Fintype.card _ ((Pattern.sew F P Q).finiteInside (p,q)) =
      Fintype.card (P.Inside p) + Fintype.card (Q.Inside q) + (F (P.mate p) (Q.mate q)).count := by
  change Fintype.card ((P.Inside p ⊕ Q.Inside q) ⊕ Fin (F (P.mate p) (Q.mate q)).count) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]

set_option maxRecDepth 12000 in
include allPairs in
theorem closed_card :
    Fintype.card ((raw HL HR).shape.Inside ((frozen HL HR).symm s)) = Fintype.card (Circle s) := by
  let l := (scan s false HL 31).chart
  let r := (scan s true HR 31).chart
  let v := allPairs (known_word false (scan s false HL 31).index) (known_word true (scan s true HR 31).index)
  have h := Fintype.card_congr (numberedCircles l r v)
  rw [show (frozen HL HR).symm s = _ from resolution_state final effective HL HR s]
  refine (joint_card final ((stages false HL).raw 31).shape ((stages true HR).raw 31).shape
    (state s false HL 31) (state s true HR 31)).trans ?_
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (inside_count s false HL 31) (inside_count s true HR 31))
    (final_properties s HL HR allPairs).1).trans ?_
  rw [h]
  simp only [Fintype.card_sum,Fintype.card_fin,sizes,l,r,Nat.add_assoc]

def sampledAt (p : (raw HL HR).shape.State) :
    (raw HL HR).Samples p (RawWord.Samples.noBoundary (s := frozen HL HR p))
      (RawWord.Samples.whole (frozen HL HR p)) := by
  simpa only [Equiv.symm_apply_apply] using closedSamples (frozen HL HR p) HL HR allPairs

include allPairs in
theorem cardAt (p : (raw HL HR).shape.State) :
    Fintype.card ((raw HL HR).shape.Inside p) = Fintype.card (Circle (frozen HL HR p)) := by
  simpa only [Equiv.symm_apply_apply] using closed_card (frozen HL HR p) HL HR allPairs

def fullChart := CircleChart.ofSamples (raw HL HR) (frozen HL HR)
  (sampledAt HL HR allPairs) (cardAt HL HR allPairs)

abbrev exterior : Fin 0 → Bool := Fin.elim0

def target : ((raw HL HR).shape.orientation (raw HL HR).oriented).Fiber exterior := ⟨(),fun k => k.elim0⟩

/-- The complete unreduced two-disk tensor realizes the frozen rational
filtered braid complex, including its oriented functional. -/
def realize : Realization (raw HL HR).marked exterior (target HL HR) :=
  (fullChart HL HR allPairs).realization CompanionWord.arcChart CompanionWord.order exterior (target HL HR)
    (quantum final effective HL HR exterior (fullChart HL HR allPairs).circles)
    (resolution_oriented final effective HL HR)
    (CircleChart.reads_samples (raw HL HR) (frozen HL HR) (sampledAt HL HR allPairs) (cardAt HL HR allPairs) exterior)

theorem rank_of_closed_solved (h : (realize HL HR allPairs).problem.Solved) :
    0 < Submission.Lib.LeeMovieRank.rank (diagram braid) true 3 := by
  have solved := ((fullChart HL HR allPairs).signed CompanionWord.order exterior).solved
    (FilteredProblem.braidProblem braid) h
  have rank := FilteredProblem.rank_of_solved braid solved
  exact rank

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
