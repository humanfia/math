-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Right13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right16

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right13SideCheckedAt0 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 0 16 = true := by decide +kernel

private theorem right13SideCheckedAt16 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 16 16 = true := by decide +kernel

private theorem right13SideCheckedAt32 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 32 16 = true := by decide +kernel

private theorem right13SideCheckedAt48 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 48 16 = true := by decide +kernel

private theorem right13SideCheckedAt64 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 64 10 = true := by decide +kernel

private theorem right13SideCheckedAt0Size32 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right13SideCheckedAt0 right13SideCheckedAt16

private theorem right13SideCheckedAt32Size32 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right13SideCheckedAt32 right13SideCheckedAt48

private theorem right13SideCheckedAt0Size64 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right13SideCheckedAt0Size32 right13SideCheckedAt32Size32

private theorem right13SideCheckedAt0Size74 : audit (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) 0 74 = true :=
  @audit_join _ 0 64 10 right13SideCheckedAt0Size64 right13SideCheckedAt64

theorem right13SideChecked : ∀ i < right13Cache.portBook.size, (SideCache.validAt right13Sides right13Crossing right13Layout right13Cache) i = true :=
  fun i hi => audit_at right13SideCheckedAt0Size74 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right14SideCheckedAt0 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 0 16 = true := by decide +kernel

private theorem right14SideCheckedAt16 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 16 16 = true := by decide +kernel

private theorem right14SideCheckedAt32 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 32 16 = true := by decide +kernel

private theorem right14SideCheckedAt48 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 48 16 = true := by decide +kernel

private theorem right14SideCheckedAt64 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 64 16 = true := by decide +kernel

private theorem right14SideCheckedAt80 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 80 2 = true := by decide +kernel

private theorem right14SideCheckedAt0Size32 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right14SideCheckedAt0 right14SideCheckedAt16

private theorem right14SideCheckedAt32Size32 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right14SideCheckedAt32 right14SideCheckedAt48

private theorem right14SideCheckedAt64Size18 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 64 18 = true :=
  @audit_join _ 64 16 2 right14SideCheckedAt64 right14SideCheckedAt80

private theorem right14SideCheckedAt0Size64 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right14SideCheckedAt0Size32 right14SideCheckedAt32Size32

private theorem right14SideCheckedAt0Size82 : audit (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) 0 82 = true :=
  @audit_join _ 0 64 18 right14SideCheckedAt0Size64 right14SideCheckedAt64Size18

theorem right14SideChecked : ∀ i < right14Cache.portBook.size, (SideCache.validAt right14Sides right14Crossing right14Layout right14Cache) i = true :=
  fun i hi => audit_at right14SideCheckedAt0Size82 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right15SideCheckedAt0 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 0 16 = true := by decide +kernel

private theorem right15SideCheckedAt16 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 16 16 = true := by decide +kernel

private theorem right15SideCheckedAt32 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 32 16 = true := by decide +kernel

private theorem right15SideCheckedAt48 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 48 16 = true := by decide +kernel

private theorem right15SideCheckedAt64 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 64 16 = true := by decide +kernel

private theorem right15SideCheckedAt80 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 80 4 = true := by decide +kernel

private theorem right15SideCheckedAt0Size32 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right15SideCheckedAt0 right15SideCheckedAt16

private theorem right15SideCheckedAt32Size32 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right15SideCheckedAt32 right15SideCheckedAt48

private theorem right15SideCheckedAt64Size20 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 64 20 = true :=
  @audit_join _ 64 16 4 right15SideCheckedAt64 right15SideCheckedAt80

private theorem right15SideCheckedAt0Size64 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right15SideCheckedAt0Size32 right15SideCheckedAt32Size32

private theorem right15SideCheckedAt0Size84 : audit (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) 0 84 = true :=
  @audit_join _ 0 64 20 right15SideCheckedAt0Size64 right15SideCheckedAt64Size20

theorem right15SideChecked : ∀ i < right15Cache.portBook.size, (SideCache.validAt right15Sides right15Crossing right15Layout right15Cache) i = true :=
  fun i hi => audit_at right15SideCheckedAt0Size84 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right16SideCheckedAt0 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 0 16 = true := by decide +kernel

private theorem right16SideCheckedAt16 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 16 16 = true := by decide +kernel

private theorem right16SideCheckedAt32 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 32 16 = true := by decide +kernel

private theorem right16SideCheckedAt48 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 48 16 = true := by decide +kernel

private theorem right16SideCheckedAt64 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 64 16 = true := by decide +kernel

private theorem right16SideCheckedAt80 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 80 4 = true := by decide +kernel

private theorem right16SideCheckedAt0Size32 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right16SideCheckedAt0 right16SideCheckedAt16

private theorem right16SideCheckedAt32Size32 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right16SideCheckedAt32 right16SideCheckedAt48

private theorem right16SideCheckedAt64Size20 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 64 20 = true :=
  @audit_join _ 64 16 4 right16SideCheckedAt64 right16SideCheckedAt80

private theorem right16SideCheckedAt0Size64 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right16SideCheckedAt0Size32 right16SideCheckedAt32Size32

private theorem right16SideCheckedAt0Size84 : audit (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) 0 84 = true :=
  @audit_join _ 0 64 20 right16SideCheckedAt0Size64 right16SideCheckedAt64Size20

theorem right16SideChecked : ∀ i < right16Cache.portBook.size, (SideCache.validAt right16Sides right16Crossing right16Layout right16Cache) i = true :=
  fun i hi => audit_at right16SideCheckedAt0Size84 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
