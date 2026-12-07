-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Left21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left24

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left21SideCheckedAt0 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 0 16 = true := by decide +kernel

private theorem left21SideCheckedAt16 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 16 16 = true := by decide +kernel

private theorem left21SideCheckedAt32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 32 16 = true := by decide +kernel

private theorem left21SideCheckedAt48 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 48 16 = true := by decide +kernel

private theorem left21SideCheckedAt64 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 64 16 = true := by decide +kernel

private theorem left21SideCheckedAt80 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 80 16 = true := by decide +kernel

private theorem left21SideCheckedAt96 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 96 16 = true := by decide +kernel

private theorem left21SideCheckedAt112 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 112 16 = true := by decide +kernel

private theorem left21SideCheckedAt128 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 128 16 = true := by decide +kernel

private theorem left21SideCheckedAt144 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 144 16 = true := by decide +kernel

private theorem left21SideCheckedAt160 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 160 16 = true := by decide +kernel

private theorem left21SideCheckedAt176 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 176 16 = true := by decide +kernel

private theorem left21SideCheckedAt192 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 192 16 = true := by decide +kernel

private theorem left21SideCheckedAt208 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 208 16 = true := by decide +kernel

private theorem left21SideCheckedAt224 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 224 16 = true := by decide +kernel

private theorem left21SideCheckedAt240 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 240 16 = true := by decide +kernel

private theorem left21SideCheckedAt256 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 256 6 = true := by decide +kernel

private theorem left21SideCheckedAt0Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left21SideCheckedAt0 left21SideCheckedAt16

private theorem left21SideCheckedAt32Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left21SideCheckedAt32 left21SideCheckedAt48

private theorem left21SideCheckedAt64Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left21SideCheckedAt64 left21SideCheckedAt80

private theorem left21SideCheckedAt96Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left21SideCheckedAt96 left21SideCheckedAt112

private theorem left21SideCheckedAt128Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left21SideCheckedAt128 left21SideCheckedAt144

private theorem left21SideCheckedAt160Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left21SideCheckedAt160 left21SideCheckedAt176

private theorem left21SideCheckedAt192Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left21SideCheckedAt192 left21SideCheckedAt208

private theorem left21SideCheckedAt224Size32 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left21SideCheckedAt224 left21SideCheckedAt240

private theorem left21SideCheckedAt0Size64 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left21SideCheckedAt0Size32 left21SideCheckedAt32Size32

private theorem left21SideCheckedAt64Size64 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left21SideCheckedAt64Size32 left21SideCheckedAt96Size32

private theorem left21SideCheckedAt128Size64 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left21SideCheckedAt128Size32 left21SideCheckedAt160Size32

private theorem left21SideCheckedAt192Size64 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left21SideCheckedAt192Size32 left21SideCheckedAt224Size32

private theorem left21SideCheckedAt0Size128 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left21SideCheckedAt0Size64 left21SideCheckedAt64Size64

private theorem left21SideCheckedAt128Size128 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left21SideCheckedAt128Size64 left21SideCheckedAt192Size64

private theorem left21SideCheckedAt0Size256 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left21SideCheckedAt0Size128 left21SideCheckedAt128Size128

private theorem left21SideCheckedAt0Size262 : audit (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) 0 262 = true :=
  @audit_join _ 0 256 6 left21SideCheckedAt0Size256 left21SideCheckedAt256

theorem left21SideChecked : ∀ i < left21Cache.portBook.size, (SideCache.validAt left21Sides left21Crossing left21Layout left21Cache) i = true :=
  fun i hi => audit_at left21SideCheckedAt0Size262 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left22SideCheckedAt0 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 0 16 = true := by decide +kernel

private theorem left22SideCheckedAt16 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 16 16 = true := by decide +kernel

private theorem left22SideCheckedAt32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 32 16 = true := by decide +kernel

private theorem left22SideCheckedAt48 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 48 16 = true := by decide +kernel

private theorem left22SideCheckedAt64 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 64 16 = true := by decide +kernel

private theorem left22SideCheckedAt80 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 80 16 = true := by decide +kernel

private theorem left22SideCheckedAt96 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 96 16 = true := by decide +kernel

private theorem left22SideCheckedAt112 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 112 16 = true := by decide +kernel

private theorem left22SideCheckedAt128 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 128 16 = true := by decide +kernel

private theorem left22SideCheckedAt144 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 144 16 = true := by decide +kernel

private theorem left22SideCheckedAt160 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 160 16 = true := by decide +kernel

private theorem left22SideCheckedAt176 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 176 16 = true := by decide +kernel

private theorem left22SideCheckedAt192 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 192 16 = true := by decide +kernel

private theorem left22SideCheckedAt208 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 208 16 = true := by decide +kernel

private theorem left22SideCheckedAt224 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 224 16 = true := by decide +kernel

private theorem left22SideCheckedAt240 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 240 16 = true := by decide +kernel

private theorem left22SideCheckedAt256 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 256 8 = true := by decide +kernel

private theorem left22SideCheckedAt0Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left22SideCheckedAt0 left22SideCheckedAt16

private theorem left22SideCheckedAt32Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left22SideCheckedAt32 left22SideCheckedAt48

private theorem left22SideCheckedAt64Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left22SideCheckedAt64 left22SideCheckedAt80

private theorem left22SideCheckedAt96Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left22SideCheckedAt96 left22SideCheckedAt112

private theorem left22SideCheckedAt128Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left22SideCheckedAt128 left22SideCheckedAt144

private theorem left22SideCheckedAt160Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left22SideCheckedAt160 left22SideCheckedAt176

private theorem left22SideCheckedAt192Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left22SideCheckedAt192 left22SideCheckedAt208

private theorem left22SideCheckedAt224Size32 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left22SideCheckedAt224 left22SideCheckedAt240

private theorem left22SideCheckedAt0Size64 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left22SideCheckedAt0Size32 left22SideCheckedAt32Size32

private theorem left22SideCheckedAt64Size64 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left22SideCheckedAt64Size32 left22SideCheckedAt96Size32

private theorem left22SideCheckedAt128Size64 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left22SideCheckedAt128Size32 left22SideCheckedAt160Size32

private theorem left22SideCheckedAt192Size64 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left22SideCheckedAt192Size32 left22SideCheckedAt224Size32

private theorem left22SideCheckedAt0Size128 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left22SideCheckedAt0Size64 left22SideCheckedAt64Size64

private theorem left22SideCheckedAt128Size128 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left22SideCheckedAt128Size64 left22SideCheckedAt192Size64

private theorem left22SideCheckedAt0Size256 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left22SideCheckedAt0Size128 left22SideCheckedAt128Size128

private theorem left22SideCheckedAt0Size264 : audit (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left22SideCheckedAt0Size256 left22SideCheckedAt256

theorem left22SideChecked : ∀ i < left22Cache.portBook.size, (SideCache.validAt left22Sides left22Crossing left22Layout left22Cache) i = true :=
  fun i hi => audit_at left22SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left23SideCheckedAt0 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 0 16 = true := by decide +kernel

private theorem left23SideCheckedAt16 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 16 16 = true := by decide +kernel

private theorem left23SideCheckedAt32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 32 16 = true := by decide +kernel

private theorem left23SideCheckedAt48 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 48 16 = true := by decide +kernel

private theorem left23SideCheckedAt64 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 64 16 = true := by decide +kernel

private theorem left23SideCheckedAt80 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 80 16 = true := by decide +kernel

private theorem left23SideCheckedAt96 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 96 16 = true := by decide +kernel

private theorem left23SideCheckedAt112 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 112 16 = true := by decide +kernel

private theorem left23SideCheckedAt128 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 128 16 = true := by decide +kernel

private theorem left23SideCheckedAt144 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 144 16 = true := by decide +kernel

private theorem left23SideCheckedAt160 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 160 16 = true := by decide +kernel

private theorem left23SideCheckedAt176 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 176 16 = true := by decide +kernel

private theorem left23SideCheckedAt192 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 192 16 = true := by decide +kernel

private theorem left23SideCheckedAt208 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 208 16 = true := by decide +kernel

private theorem left23SideCheckedAt224 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 224 16 = true := by decide +kernel

private theorem left23SideCheckedAt240 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 240 16 = true := by decide +kernel

private theorem left23SideCheckedAt256 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 256 8 = true := by decide +kernel

private theorem left23SideCheckedAt0Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left23SideCheckedAt0 left23SideCheckedAt16

private theorem left23SideCheckedAt32Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left23SideCheckedAt32 left23SideCheckedAt48

private theorem left23SideCheckedAt64Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left23SideCheckedAt64 left23SideCheckedAt80

private theorem left23SideCheckedAt96Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left23SideCheckedAt96 left23SideCheckedAt112

private theorem left23SideCheckedAt128Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left23SideCheckedAt128 left23SideCheckedAt144

private theorem left23SideCheckedAt160Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left23SideCheckedAt160 left23SideCheckedAt176

private theorem left23SideCheckedAt192Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left23SideCheckedAt192 left23SideCheckedAt208

private theorem left23SideCheckedAt224Size32 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left23SideCheckedAt224 left23SideCheckedAt240

private theorem left23SideCheckedAt0Size64 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left23SideCheckedAt0Size32 left23SideCheckedAt32Size32

private theorem left23SideCheckedAt64Size64 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left23SideCheckedAt64Size32 left23SideCheckedAt96Size32

private theorem left23SideCheckedAt128Size64 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left23SideCheckedAt128Size32 left23SideCheckedAt160Size32

private theorem left23SideCheckedAt192Size64 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left23SideCheckedAt192Size32 left23SideCheckedAt224Size32

private theorem left23SideCheckedAt0Size128 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left23SideCheckedAt0Size64 left23SideCheckedAt64Size64

private theorem left23SideCheckedAt128Size128 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left23SideCheckedAt128Size64 left23SideCheckedAt192Size64

private theorem left23SideCheckedAt0Size256 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left23SideCheckedAt0Size128 left23SideCheckedAt128Size128

private theorem left23SideCheckedAt0Size264 : audit (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left23SideCheckedAt0Size256 left23SideCheckedAt256

theorem left23SideChecked : ∀ i < left23Cache.portBook.size, (SideCache.validAt left23Sides left23Crossing left23Layout left23Cache) i = true :=
  fun i hi => audit_at left23SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left24SideCheckedAt0 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 0 16 = true := by decide +kernel

private theorem left24SideCheckedAt16 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 16 16 = true := by decide +kernel

private theorem left24SideCheckedAt32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 32 16 = true := by decide +kernel

private theorem left24SideCheckedAt48 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 48 16 = true := by decide +kernel

private theorem left24SideCheckedAt64 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 64 16 = true := by decide +kernel

private theorem left24SideCheckedAt80 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 80 16 = true := by decide +kernel

private theorem left24SideCheckedAt96 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 96 16 = true := by decide +kernel

private theorem left24SideCheckedAt112 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 112 16 = true := by decide +kernel

private theorem left24SideCheckedAt128 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 128 16 = true := by decide +kernel

private theorem left24SideCheckedAt144 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 144 16 = true := by decide +kernel

private theorem left24SideCheckedAt160 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 160 16 = true := by decide +kernel

private theorem left24SideCheckedAt176 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 176 16 = true := by decide +kernel

private theorem left24SideCheckedAt192 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 192 16 = true := by decide +kernel

private theorem left24SideCheckedAt208 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 208 16 = true := by decide +kernel

private theorem left24SideCheckedAt224 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 224 16 = true := by decide +kernel

private theorem left24SideCheckedAt240 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 240 16 = true := by decide +kernel

private theorem left24SideCheckedAt256 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 256 8 = true := by decide +kernel

private theorem left24SideCheckedAt0Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left24SideCheckedAt0 left24SideCheckedAt16

private theorem left24SideCheckedAt32Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left24SideCheckedAt32 left24SideCheckedAt48

private theorem left24SideCheckedAt64Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left24SideCheckedAt64 left24SideCheckedAt80

private theorem left24SideCheckedAt96Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left24SideCheckedAt96 left24SideCheckedAt112

private theorem left24SideCheckedAt128Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left24SideCheckedAt128 left24SideCheckedAt144

private theorem left24SideCheckedAt160Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left24SideCheckedAt160 left24SideCheckedAt176

private theorem left24SideCheckedAt192Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left24SideCheckedAt192 left24SideCheckedAt208

private theorem left24SideCheckedAt224Size32 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left24SideCheckedAt224 left24SideCheckedAt240

private theorem left24SideCheckedAt0Size64 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left24SideCheckedAt0Size32 left24SideCheckedAt32Size32

private theorem left24SideCheckedAt64Size64 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left24SideCheckedAt64Size32 left24SideCheckedAt96Size32

private theorem left24SideCheckedAt128Size64 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left24SideCheckedAt128Size32 left24SideCheckedAt160Size32

private theorem left24SideCheckedAt192Size64 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left24SideCheckedAt192Size32 left24SideCheckedAt224Size32

private theorem left24SideCheckedAt0Size128 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left24SideCheckedAt0Size64 left24SideCheckedAt64Size64

private theorem left24SideCheckedAt128Size128 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left24SideCheckedAt128Size64 left24SideCheckedAt192Size64

private theorem left24SideCheckedAt0Size256 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left24SideCheckedAt0Size128 left24SideCheckedAt128Size128

private theorem left24SideCheckedAt0Size264 : audit (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left24SideCheckedAt0Size256 left24SideCheckedAt256

theorem left24SideChecked : ∀ i < left24Cache.portBook.size, (SideCache.validAt left24Sides left24Crossing left24Layout left24Cache) i = true :=
  fun i hi => audit_at left24SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
