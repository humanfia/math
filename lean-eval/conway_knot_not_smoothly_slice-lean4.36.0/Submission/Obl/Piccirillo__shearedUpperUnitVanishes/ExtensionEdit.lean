-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ExtensionEdit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionDifferential
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAssembly

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionEdit

open ColorBundle DiskReplay DiskReplay.DiskValue ExtensionBasis ExtensionRead ExtensionDifferential
open scoped Classical
noncomputable section

variable {r : Bool} {i : Fin 31} {S : Stage} {H : (DiskMatchingData.stage r i).Valid}
variable (V : S.Attachment) (K : ExtensionPorts.Geometry r i H S)
variable (P : Pattern (Fin (DiskMatchingData.layout r i).before)) (o : P.State)
variable (po : P.mate o = SemanticDisk.packedMate S.before.oriented)

abbrev newTarget := (Pattern.sew (chart r i H) P (RawWord.crossing S.crossing.negative).shape).orientation
  (o,S.crossing.negative)

variable {φ : Color (DiskMatchingData.layout r i).after}

def unitPair (z : (newTarget (S := S) (H := H) P o).Fiber φ) : (chart r i H).Pair (P.orientation o)
    ((RawWord.crossing S.crossing.negative).shape.orientation S.crossing.negative) φ :=
  ⟨((),()),z.property⟩

include K po in
theorem described_unit (z : (newTarget (S := S) (H := H) P o).Fiber φ) :
    StageSelectors.Describes ((chart r i H).cell (P.orientation o)
      ((RawWord.crossing S.crossing.negative).shape.orientation S.crossing.negative) (unitPair P o z).val)
        (ExtensionPorts.side S S.before.oriented S.crossing.negative) := by
  change StageSelectors.Describes ((chart r i H) (P.mate o) _) _
  rw [po]
  exact K.oriented.chart

include V K po in
theorem unit_fits (z : (newTarget (S := S) (H := H) P o).Fiber φ) :
    fits S.expanded.oriented (SeamMatrix.castColor K.widths.outer.symm φ) = true := by
  apply fits_cast
  rw [Expansion.Attachment.oriented S V]
  apply ExtensionPorts.fits_packed K.oriented.after
  rw [← (described_unit K P o po z).mate]
  exact z.property

include po in
theorem marked (z : (newTarget (S := S) (H := H) P o).Fiber φ) (a : (expanded S r i).Fiber φ) :
    (reader S.expanded (newTarget (S := S) (H := H) P o)).U φ z a =
    ((chart r i H).assembly.paste (reader S.before (P.orientation o)) (RawWord.crossing S.crossing.negative).marked
      (Pattern.output (chart r i H) P (RawWord.crossing S.crossing.negative).shape o S.crossing.negative)).U φ z ((ren V K).fiber φ a) := by
  let ψ := SeamMatrix.castColor K.widths.outer.symm φ
  have numeric := Expansion.Attachment.colored_mark S V ψ a.val.val.isLt (fits_at V K a) (unit_fits V K P o po z)
  have eq := selected K.widths.outer.symm φ S.expanded.mark a.val.val.val (S.expanded.vertex a.val.val.val).matching S.expanded.oriented
  refine eq.symm.trans (numeric.trans (Eq.symm ?_))
  refine (Pattern.output_row (chart r i H) P (RawWord.crossing S.crossing.negative).shape o S.crossing.negative
    ((chart r i H).assembly.tensor (reader S.before (P.orientation o)).U (RawWord.crossing S.crossing.negative).marked.U)
    z ((ren V K).fiber φ a)).trans ?_
  erw [fiber V K a]
  let A := pair V K a
  let Z := unitPair P o z
  have op := SeamRow.tensor (chart r i H) K.widths (reader S.before (P.orientation o)).U
    (RawWord.crossing S.crossing.negative).marked.U Z A (child a) S.before.oriented S.crossing.negative
    S.crossing.negative 0 S.before.mark
    (K.live (children V.extension a.val).1.1 (child a).bit).chart (described_unit K P o po z)
    (fun _ _ _ => rfl) (fun τ hz ha => (leaf_mark S.crossing τ ⟨_,hz⟩ ⟨_,ha⟩).trans (ite_instances _ _ _ _))
  have none (n : ℕ) : labels n 0 = (fun _ => false) := by funext j; simp [labels]
  rw [none] at op
  exact op

/-- A verified crossing attachment is a marked, rationally graded edit from
the physical sewn complex to the expanded integer table. -/
def edit : Edit ((chart r i H).assembly.paste (reader S.before (P.orientation o))
    (RawWord.crossing S.crossing.negative).marked (Pattern.output (chart r i H) P (RawWord.crossing S.crossing.negative).shape o S.crossing.negative))
    (reader S.expanded (newTarget (S := S) (H := H) P o)) :=
  (ren V K).edit _ _ (fun _ => differential V K P o) (fun _ => marked V K P o po)

variable (HH : CompanionScan.Valid r)

include V in
theorem attach
    (K : ExtensionPorts.Geometry r i (HH i) S)
    (negative : S.crossing.negative = (CompanionScan.stages r HH).negative i)
    (prior : S.before.oriented = OrientedDiskScan.word r i.castSucc)
    (out : S.expanded.oriented = OrientedDiskScan.word r i.succ) :
    Reduces (CompanionScan.extended r HH i S.before) (CompanionScan.stageRead r i.succ HH S.expanded) := by
  let X := (CompanionScan.stages r HH).raw i.castSucc
  have match_old : X.shape.mate X.oriented = SemanticDisk.packedMate S.before.oriented :=
    (CompanionScan.oriented_mate r HH i.castSucc).trans (congrArg SemanticDisk.packedMate prior.symm)
  have e := edit V K X.shape X.oriented match_old
  rw [stage_reader HH _ out]
  unfold CompanionScan.extended
  rw [stage_reader HH _ prior]
  let M (b : Bool) := Edit
    ((chart r i (HH i)).assembly.paste (reader S.before (X.shape.orientation X.oriented)) (RawWord.crossing b).marked
      (Pattern.output (chart r i (HH i)) X.shape (RawWord.crossing b).shape X.oriented b))
    (reader S.expanded ((Pattern.sew (chart r i (HH i)) X.shape (RawWord.crossing b).shape).orientation (X.oriented,b)))
  have actual : M ((CompanionScan.stages r HH).negative i) := Eq.mp (congrArg M negative) e
  exact .single actual

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionEdit
