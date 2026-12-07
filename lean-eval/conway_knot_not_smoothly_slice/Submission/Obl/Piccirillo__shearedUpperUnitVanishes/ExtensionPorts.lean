-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ExtensionPorts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColoredRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionBasis
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplayDiskPivot
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SeamMatrix

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionPorts

open ColorBundle DiskReplay DiskReplay.DiskValue ExtensionBasis
open scoped Classical
noncomputable section

abbrev side (S : Stage) (w : ℕ) (b : Bool) := Joint.fromKey S.crossing S.layout S.books ⟨w,b⟩

theorem side_ports (S : Stage) (V : S.Attachment) (w : ℕ) (b : Bool) :
    (S.crossing.geometry S.before).ports ⟨w,b⟩ = ((side S w b).matching,(side S w b).count) := by
  rw [← V.ports]
  rfl

variable {r : Bool} {i : Fin 31} {S : Stage} (V : S.Attachment)
variable (H : (DiskMatchingData.stage r i).Valid)

theorem fits_packed {n w : ℕ} (M : PackedDiskMatching.IsMatching n w) {φ : Color n}
    (hf : Fits (SemanticDisk.packedMate w) φ) : fits w φ = true :=
  decide_eq_true (by rwa [ReplaySemanticDisk.partner_eq M, ← SemanticDisk.packedMate_eq M])

structure Described (r : Bool) (i : Fin 31) (H : (DiskMatchingData.stage r i).Valid)
    (S : Stage) (w : ℕ) (b : Bool) : Prop where
  chart : StageSelectors.Describes
    (StageSeamCharts.charts r i H (SemanticDisk.packedMate w)
      ((RawWord.crossing S.crossing.negative).shape.mate b)) (side S w b)
  before : PackedDiskMatching.IsMatching (DiskMatchingData.layout r i).before w
  after : PackedDiskMatching.IsMatching (DiskMatchingData.layout r i).after (side S w b).matching
  listed : w ∈ (DiskMatchingData.codes r i.castSucc).toList

include V in
theorem from_hit (agree : StageSelectors.Aligns (DiskMatchingData.stage r i) S.directory S.layout)
    (w : ℕ) (b : Bool) (hit : S.books.portBook.hit portCodec ⟨w,b⟩ = true) : Described r i H S w b := by
  obtain ⟨X⟩ := StageSelectors.row_exists agree S.crossing (Forest.on_hit _ _ _ _ V.forest _ hit)
  let ok := (H X.index (b == S.crossing.negative)).2.2
  refine ⟨StageSelectors.describes_stage H X,?_,?_,?_⟩
  · have he : _ = w := X.source
    rw [← he]
    exact ok.oldMatch
  · have he : _ = (side S w b).matching := X.target
    rw [← he]
    exact ok.newMatch
  · have hs : (DiskMatchingData.stage r i).before.getD X.index.val 0 = w := X.source
    rw [← hs]
    change (DiskMatchingData.stage r i).before.getD X.index.val 0 ∈ (DiskMatchingData.stage r i).before.toList
    simp only [Array.getD,X.index.isLt,dite_true]
    exact Array.getElem_mem_toList ..

structure Geometry (r : Bool) (i : Fin 31) (H : (DiskMatchingData.stage r i).Valid) (S : Stage) : Prop where
  widths : SeamMatrix.Widths (DiskMatchingData.layout r i) S.layout
  live : ∀ (a : ID S.before) b, Described r i H S (S.before.vertex a.val.val).matching b
  oriented : Described r i H S S.before.oriented S.crossing.negative

include V in
theorem of_hits (agree : StageSelectors.Aligns (DiskMatchingData.stage r i) S.directory S.layout)
    (live : ∀ (a : ID S.before) (b : Bool), S.books.portBook.hit portCodec ⟨(S.before.vertex a.val.val).matching,b⟩ = true)
    (marked : S.books.portBook.hit portCodec ⟨S.before.oriented,S.crossing.negative⟩ = true) : Geometry r i H S :=
  ⟨⟨agree.oldWidth,agree.outerWidth,agree.size⟩,fun a b => from_hit V H agree _ b (live a b),
    from_hit V H agree _ _ marked⟩

variable {H} (K : Geometry r i H S)

include V K in
theorem laws : PortsLaw (StageSeamCharts.charts r i H) S.crossing S.before where
  count a b := (K.live a b).chart.count.trans (congrArg Prod.snd (side_ports S V _ _)).symm
  mate a b := (K.live a b).chart.mate.trans (congrArg SemanticDisk.packedMate
    (congrArg Prod.fst (side_ports S V _ _)).symm)

include K in
theorem old_identity (a : ID S.before) (ψ : Color (DiskMatchingData.layout r i).before)
    (hf : Fits (SemanticDisk.packedMate (S.before.vertex a.val.val).matching) ψ) :
    value ψ (S.before.vertex a.val.val).matching (S.before.vertex a.val.val).matching 0 = 1 :=
  ReplaySemanticDisk.identity_on_table r i.castSucc _ (K.live a false).listed ψ
    (fits_packed (K.live a false).before hf)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionPorts
