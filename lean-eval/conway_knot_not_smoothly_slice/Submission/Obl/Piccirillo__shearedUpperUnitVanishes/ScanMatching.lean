-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ScanMatching.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamReadout

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open Submission.Lib.BraidLee
open ColorBundle CompanionDegrees CompanionFrontiers RawDiskChart
open DiskMatchingData DiskWiring PackedDiskMatching
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteInside

/-- Each new free color of a stage chart is read at one slot of the wiring. -/
def SamplesSlots {L : Layout} {m : Fin L.before → Fin L.before} {n : Fin 4 → Fin 4}
    (C : SeamChart (LedgerSeamChart.wiring L) m n) : Prop :=
  ∃ pt : Fin C.count → Fin (Size L), ∀ φ θ, (C.colors φ θ).val = θ.val.val ∘ pt

variable (s : Resolution braid) (r : Bool) (H : Valid r) (i : Fin 31)
abbrev rowIndex : MatchingDictionary.Index (stage r i) := ((scan s r H i.castSucc).index,verticalAt s r i)
abbrev move := (stage r i).transition (rowIndex s r H i).1.val (rowIndex s r H i).2
abbrev chosen := (stages r H).charts i
    (((stages r H).raw i.castSucc).shape.mate (state s r H i.castSucc))
    ((RawWord.crossing ((stages r H).negative i)).shape.mate (s (cell r i)))

private theorem quad_vertical :
    (RawWord.crossing ((stages r H).negative i)).shape.mate (s (cell r i)) =
      quadMate (verticalAt s r i) := by
  change quadMate (s (cell r i) == negative (cell r i)) = quadMate (decide (s (cell r i) = negative (cell r i)))
  cases s (cell r i) <;> cases negative (cell r i) <;> rfl

theorem recorded_properties
    (hm : ((stages r H).raw i.castSucc).shape.mate (state s r H i.castSucc) =
      (scan s r H i.castSucc).chart.matching.mate) :
    (chosen s r H i).mate = (scan s r H i.succ).chart.matching.mate ∧
    (chosen s r H i).count = ClosedCount (move s r H i) ∧ SamplesSlots (chosen s r H i) := by
  unfold chosen
  rw [hm,quad_vertical]
  change let p := MatchingDictionary.input (stage r i) (H i) (rowIndex s r H i)
         (StageSeamCharts.charts r i (H i) p.1 p.2).mate = _ ∧
         (StageSeamCharts.charts r i (H i) p.1 p.2).count = _ ∧
         SamplesSlots (StageSeamCharts.charts r i (H i) p.1 p.2)
  dsimp only
  rw [StageSeamCharts.on_record r i (H i) (rowIndex s r H i)]
  exact ⟨rfl,rfl,⟨DiskSeamReadout.closedSlot (H i _ _).2.2,fun _ _ => rfl⟩⟩

theorem matching : ∀ j : Fin 32,
    ((stages r H).raw j).shape.mate (state s r H j) = (scan s r H j).chart.matching.mate := by
  refine Fin.induction ?_ ?_
  · funext k
    have no : IsEmpty (Fin (frontier r 0).length) := (stages r H).zero
    exact (no.false k).elim
  · intro j ih
    exact (recorded_properties s r H j ih).1

theorem inside_count : ∀ j : Fin 32,
    Fintype.card (((stages r H).raw j).shape.Inside (state s r H j)) = (scan s r H j).chart.closed := by
  refine Fin.induction ?_ ?_
  · change Fintype.card Empty = _
    have e : (scan s r H 0).chart.closed = 0 := by cases r <;> rfl
    rw [e]; rfl
  · intro j ih
    change Fintype.card (((((stages r H).raw j.castSucc).shape.Inside (state s r H j.castSucc)) ⊕ Empty) ⊕ Fin (chosen s r H j).count) =
      (scan s r H j.castSucc).chart.closed + ClosedCount (move s r H j)
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,(show Fintype.card Empty = 0 from rfl),add_zero,
      (recorded_properties s r H j (matching s r H _)).2.1,ih]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
