-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStage.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStage.lean. -/

/-! A stage of a half-braid scan, retaining all pre-cancellation numerical
IDs across both the checked expansion and the reduced disk. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

/-- All finite checks at one stage, including the two actual color laws.
The vertical Schur replay consumes the product slots and the before/after
column checks of the pivot schedule. -/
structure Stage.Verified (s : Stage) : Prop where
  geometry : s.layout = (s.crossing.context s.before).layout
  operations : s.books.ops s.crossing s.layout = s.crossing.geometry s.before
  extension : Extension s.crossing s.before s.expanded s.chart.fromId s.chart.idOf
  coverage : Coverage.Covered s.books.liftBook s.crossing s.before s.expanded s.chart
  forest : ∀ i < s.books.portBook.size, Forest.checkPort s.directory s.crossing s.layout s.books i = true
  joint : ∀ i < s.books.liftBook.size, Joint.entryCheck s.crossing s.layout s.books i = true
  products : ∀ i < 2^s.products.bits, Products.slotCheck s.products (Products.mult s.products) i = true
  colors : ∀ i < 2^s.products.bits, Products.colorSlot s.products i = true

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
