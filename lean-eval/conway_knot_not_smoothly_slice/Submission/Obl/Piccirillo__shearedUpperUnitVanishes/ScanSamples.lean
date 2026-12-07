-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ScanSamples.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ScanMatching
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ArcSamples

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open Submission.Lib.BraidLee
open ColorBundle DiskLayoutGeometry DiskMatchingData PackedDiskMatching
open CompanionDegrees CompanionFrontiers
open scoped Classical
noncomputable section

variable (s : Resolution braid) (r : Bool) (H : Valid r)

/-- One actual arc of the frozen braid is sampled for each intermediate
internal circle. Reading with these samples produces exactly the prefix. -/
def diskSamples : (j : Fin 32) → ((stages r H).raw j).Samples (state s r H j)
    (boundary s r j) (prefixWord s r j) := by
  refine Fin.induction ?_ ?_
  · refine ⟨Empty.elim,?_⟩
    intro u φ _
    exact ⟨⟨⟨(),u ∘ Empty.elim⟩,fun _ => rfl⟩,rfl,rfl⟩
  · intro i x
    let h := (recorded_properties s r H i (matching s r H _)).2.2
    rw [show prefixWord s r i.succ = _ from funext (prefix_succ s r i)]
    exact RawWord.Samples.sew ((stages r H).charts i) ((stages r H).effective i) x
      (crossingSample s (cell r i)) (boundary s r i.succ) (slotColors s r i)
      (slot_left s r i) (slot_right s r i) (atSlot s r i ∘ h.choose)
      (fun u fits => h.choose_spec _ ⟨slotColors s r i u,fits⟩)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
