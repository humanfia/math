-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/ScanEndpoint.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.UnitEvaluation
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAssembly

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open ColorBundle ColorBundle.Charts CompanionScan SemanticDisk DiskReplay
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem retargeted (r : Bool) (j : Fin 32) (H : Valid r) (t : DiskReplay.Table) :
    stageRead r j H t ≍ canonical r j t :=
  marked_heq_of_rows (orientation_agrees r H j) _ _ rfl (targetIndex r j H) (fun _ _ _ => rfl)
    (fun _ => inferInstanceAs (Subsingleton {_x : Unit // _}))

private theorem replay_heq {a b : DiskReplay.Table} {i j : ℤ} (h : a = b) (q : i = j) :
    ReplaySemanticDisk.read a i ≍ ReplaySemanticDisk.read b j := by subst b j; rfl

private theorem actual_left : placed false 31 left31Reduced = left31Reduced :=
  placed_eq _ _ _ (by decide +kernel) (by decide +kernel)
private theorem actual_right : placed true 31 right31Reduced = right31Reduced :=
  placed_eq _ _ _ (by decide +kernel) (by decide +kernel)

private def seamPoint (a b : Fin 12 → Fin 12) (s t : ℤ) (φ : Fin 0 → Bool) :
    (final.joined (oneTarget a s) (oneTarget b t)).Fiber φ :=
  ⟨⟨((),()),fun _ => false⟩,fun _ => rfl⟩

private theorem seamPoint_heq {a b c d : Fin 12 → Fin 12} {i j k l : ℤ} (φ : Fin 0 → Bool)
    (ha : a = c) (hb : b = d) (hi : i = k) (hj : j = l) :
    seamPoint a b i j φ ≍ seamPoint c d k l φ := by subst c d k l; rfl

private theorem seamPoint_unit (φ : Fin 0 → Bool) :
    seamPoint (packedMate leftStage.data.oriented) (packedMate rightStage.data.oriented)
      leftStage.markedQuantum rightStage.markedQuantum φ = unitPoint (n := 12) leftStage rightStage φ := by
  apply Subtype.ext
  apply congrArg (fun f => (⟨((),()),f⟩ : (joinedOrientation (Fin 0)).Gen))
  funext i
  exact (Nat.zero_testBit _).symm

/-- Convert a rational realization of the end of the actual two scans to
the same rational matrices in the closure certificate's coordinates. -/
theorem scan_realization (HL : Valid false) (HR : Valid true)
    (X : Realization (terminal HL HR left31Reduced right31Reduced) exterior (target HL HR)) :
    ∃ Y : Realization (replayClosed (Fin 0)) exterior (unitPoint leftStage rightStage exterior),
      Y.problem = X.problem := by
  let A := (stages false HL).raw 31
  let B := (stages true HR).raw 31
  have wmL : OrientedDiskScan.word false 31 = leftStage.data.oriented := by decide +kernel
  have wmR : OrientedDiskScan.word true 31 = rightStage.data.oriented := by decide +kernel
  have qL : OrientedDiskScan.quantum false 31 = leftStage.markedQuantum := by decide +kernel
  have qR : OrientedDiskScan.quantum true 31 = rightStage.markedQuantum := by decide +kernel
  have am : A.shape.mate A.oriented = packedMate (n := 12) leftStage.data.oriented :=
    (oriented_mate false HL 31).trans (congrArg (packedMate (n := 12)) wmL)
  have bm : B.shape.mate B.oriented = packedMate (n := 12) rightStage.data.oriented :=
    (oriented_mate true HR 31).trans (congrArg (packedMate (n := 12)) wmR)
  have aq := (oriented_quantum false HL 31).trans qL
  have bq := (oriented_quantum true HR 31).trans qR
  have ht : rawTarget false 31 HL = oriented 12 leftStage := congrArg₂ oneTarget am aq
  have hu : rawTarget true 31 HR = oriented 12 rightStage := congrArg₂ oneTarget bm bq
  have ha : stageRead false 31 HL left31Reduced ≍ leftMark :=
    (retargeted false 31 HL left31Reduced).trans (replay_heq actual_left qL)
  have hb : stageRead true 31 HR right31Reduced ≍ rightMark :=
    (retargeted true 31 HR right31Reduced).trans (replay_heq actual_right qR)
  let p := Pattern.seamUnitAt final A.shape B.shape A.oriented B.oriented (target HL HR)
  have hp : p ≍ unitPoint (n := 12) leftStage rightStage exterior :=
    (seamPoint_heq exterior am bm aq bq).trans (heq_of_eq (seamPoint_unit exterior))
  apply readReindexedRealization ht hu ha hb p hp X
  exact Pattern.output_row final A.shape B.shape A.oriented B.oriented _ (target HL HR)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
