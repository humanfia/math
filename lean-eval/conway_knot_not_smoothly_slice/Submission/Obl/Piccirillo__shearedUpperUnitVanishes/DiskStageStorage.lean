-- Physical crossing-extension stage from DiskStage at o161/x0466 c6db5bec,
-- adapted there from LOT o134/x0351, d08cc0d.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestDirectory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

structure Stage where
  before : Table
  expanded : Table
  reduced : Table
  crossing : Crossing
  layout : Layout
  chart : IndexChart
  books : Lookups
  directory : Forest.Directory
  products : Products.Stage

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
