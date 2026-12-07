-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachment.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskExpansion

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachment.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

/-- Integer row and basis checks together with the local colored gluing law.
Every contributing term has a physical hit, and every hit has bounded labels. -/
structure Stage.Attachment (s : Stage) : Prop where
  geometry : s.layout = (s.crossing.context s.before).layout
  ports : (s.books.ops s.crossing s.layout).ports = (s.crossing.geometry s.before).ports
  extension : Extension s.crossing s.before s.expanded s.chart.fromId s.chart.idOf (s.books.ops s.crossing s.layout)
  bounded : ∀ q, s.books.liftBook.hit liftCodec q = true →
    ∀ p ∈ (s.books.ops s.crossing s.layout).incoming q,
      p.1 < 2^((s.crossing.geometry s.before).ports ⟨q.src,q.low⟩).2
  coverage : Coverage.Covered s.books.liftBook s.crossing s.before s.expanded s.chart
  forest : ∀ i < s.books.portBook.size, Forest.checkPort s.directory s.crossing s.layout s.books i = true
  joint : ∀ i < s.books.liftBook.size, Joint.entryCheck s.crossing s.layout s.books i = true

theorem Stage.Verified.attachment {S : Stage} (H : S.Verified) : S.Attachment where
  geometry := H.geometry
  ports := congrArg Ops.ports H.operations
  extension := H.operations.symm ▸ H.extension
  bounded q _ := by rw [H.operations]; exact Expansion.geometry_bound S.crossing S.before q
  coverage := H.coverage
  forest := H.forest
  joint := H.joint

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
