-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Right21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right24

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right21SideCheckedAt0 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 0 16 = true := by decide +kernel

private theorem right21SideCheckedAt16 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 16 16 = true := by decide +kernel

private theorem right21SideCheckedAt32 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 32 16 = true := by decide +kernel

private theorem right21SideCheckedAt48 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 48 16 = true := by decide +kernel

private theorem right21SideCheckedAt64 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 64 16 = true := by decide +kernel

private theorem right21SideCheckedAt80 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 80 16 = true := by decide +kernel

private theorem right21SideCheckedAt96 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 96 16 = true := by decide +kernel

private theorem right21SideCheckedAt112 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 112 16 = true := by decide +kernel

private theorem right21SideCheckedAt128 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 128 16 = true := by decide +kernel

private theorem right21SideCheckedAt144 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 144 16 = true := by decide +kernel

private theorem right21SideCheckedAt160 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 160 8 = true := by decide +kernel

private theorem right21SideCheckedAt0Size32 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right21SideCheckedAt0 right21SideCheckedAt16

private theorem right21SideCheckedAt32Size32 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right21SideCheckedAt32 right21SideCheckedAt48

private theorem right21SideCheckedAt64Size32 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right21SideCheckedAt64 right21SideCheckedAt80

private theorem right21SideCheckedAt96Size32 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right21SideCheckedAt96 right21SideCheckedAt112

private theorem right21SideCheckedAt128Size32 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right21SideCheckedAt128 right21SideCheckedAt144

private theorem right21SideCheckedAt0Size64 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right21SideCheckedAt0Size32 right21SideCheckedAt32Size32

private theorem right21SideCheckedAt64Size64 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right21SideCheckedAt64Size32 right21SideCheckedAt96Size32

private theorem right21SideCheckedAt128Size40 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 128 40 = true :=
  @audit_join _ 128 32 8 right21SideCheckedAt128Size32 right21SideCheckedAt160

private theorem right21SideCheckedAt0Size128 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right21SideCheckedAt0Size64 right21SideCheckedAt64Size64

private theorem right21SideCheckedAt0Size168 : audit (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) 0 168 = true :=
  @audit_join _ 0 128 40 right21SideCheckedAt0Size128 right21SideCheckedAt128Size40

theorem right21SideChecked : ∀ i < right21Cache.portBook.size, (SideCache.validAt right21Sides right21Crossing right21Layout right21Cache) i = true :=
  fun i hi => audit_at right21SideCheckedAt0Size168 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right22SideCheckedAt0 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 0 16 = true := by decide +kernel

private theorem right22SideCheckedAt16 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 16 16 = true := by decide +kernel

private theorem right22SideCheckedAt32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 32 16 = true := by decide +kernel

private theorem right22SideCheckedAt48 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 48 16 = true := by decide +kernel

private theorem right22SideCheckedAt64 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 64 16 = true := by decide +kernel

private theorem right22SideCheckedAt80 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 80 16 = true := by decide +kernel

private theorem right22SideCheckedAt96 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 96 16 = true := by decide +kernel

private theorem right22SideCheckedAt112 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 112 16 = true := by decide +kernel

private theorem right22SideCheckedAt128 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 128 16 = true := by decide +kernel

private theorem right22SideCheckedAt144 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 144 16 = true := by decide +kernel

private theorem right22SideCheckedAt160 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 160 16 = true := by decide +kernel

private theorem right22SideCheckedAt176 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 176 16 = true := by decide +kernel

private theorem right22SideCheckedAt192 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 192 16 = true := by decide +kernel

private theorem right22SideCheckedAt208 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 208 16 = true := by decide +kernel

private theorem right22SideCheckedAt0Size32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right22SideCheckedAt0 right22SideCheckedAt16

private theorem right22SideCheckedAt32Size32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right22SideCheckedAt32 right22SideCheckedAt48

private theorem right22SideCheckedAt64Size32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right22SideCheckedAt64 right22SideCheckedAt80

private theorem right22SideCheckedAt96Size32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right22SideCheckedAt96 right22SideCheckedAt112

private theorem right22SideCheckedAt128Size32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right22SideCheckedAt128 right22SideCheckedAt144

private theorem right22SideCheckedAt160Size32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right22SideCheckedAt160 right22SideCheckedAt176

private theorem right22SideCheckedAt192Size32 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right22SideCheckedAt192 right22SideCheckedAt208

private theorem right22SideCheckedAt0Size64 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right22SideCheckedAt0Size32 right22SideCheckedAt32Size32

private theorem right22SideCheckedAt64Size64 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right22SideCheckedAt64Size32 right22SideCheckedAt96Size32

private theorem right22SideCheckedAt128Size64 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right22SideCheckedAt128Size32 right22SideCheckedAt160Size32

private theorem right22SideCheckedAt0Size128 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right22SideCheckedAt0Size64 right22SideCheckedAt64Size64

private theorem right22SideCheckedAt128Size96 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 128 96 = true :=
  @audit_join _ 128 64 32 right22SideCheckedAt128Size64 right22SideCheckedAt192Size32

private theorem right22SideCheckedAt0Size224 : audit (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) 0 224 = true :=
  @audit_join _ 0 128 96 right22SideCheckedAt0Size128 right22SideCheckedAt128Size96

theorem right22SideChecked : ∀ i < right22Cache.portBook.size, (SideCache.validAt right22Sides right22Crossing right22Layout right22Cache) i = true :=
  fun i hi => audit_at right22SideCheckedAt0Size224 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right23SideCheckedAt0 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 0 16 = true := by decide +kernel

private theorem right23SideCheckedAt16 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 16 16 = true := by decide +kernel

private theorem right23SideCheckedAt32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 32 16 = true := by decide +kernel

private theorem right23SideCheckedAt48 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 48 16 = true := by decide +kernel

private theorem right23SideCheckedAt64 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 64 16 = true := by decide +kernel

private theorem right23SideCheckedAt80 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 80 16 = true := by decide +kernel

private theorem right23SideCheckedAt96 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 96 16 = true := by decide +kernel

private theorem right23SideCheckedAt112 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 112 16 = true := by decide +kernel

private theorem right23SideCheckedAt128 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 128 16 = true := by decide +kernel

private theorem right23SideCheckedAt144 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 144 16 = true := by decide +kernel

private theorem right23SideCheckedAt160 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 160 16 = true := by decide +kernel

private theorem right23SideCheckedAt176 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 176 16 = true := by decide +kernel

private theorem right23SideCheckedAt192 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 192 16 = true := by decide +kernel

private theorem right23SideCheckedAt208 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 208 16 = true := by decide +kernel

private theorem right23SideCheckedAt224 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 224 16 = true := by decide +kernel

private theorem right23SideCheckedAt240 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 240 12 = true := by decide +kernel

private theorem right23SideCheckedAt0Size32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right23SideCheckedAt0 right23SideCheckedAt16

private theorem right23SideCheckedAt32Size32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right23SideCheckedAt32 right23SideCheckedAt48

private theorem right23SideCheckedAt64Size32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right23SideCheckedAt64 right23SideCheckedAt80

private theorem right23SideCheckedAt96Size32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right23SideCheckedAt96 right23SideCheckedAt112

private theorem right23SideCheckedAt128Size32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right23SideCheckedAt128 right23SideCheckedAt144

private theorem right23SideCheckedAt160Size32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right23SideCheckedAt160 right23SideCheckedAt176

private theorem right23SideCheckedAt192Size32 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right23SideCheckedAt192 right23SideCheckedAt208

private theorem right23SideCheckedAt224Size28 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 224 28 = true :=
  @audit_join _ 224 16 12 right23SideCheckedAt224 right23SideCheckedAt240

private theorem right23SideCheckedAt0Size64 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right23SideCheckedAt0Size32 right23SideCheckedAt32Size32

private theorem right23SideCheckedAt64Size64 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right23SideCheckedAt64Size32 right23SideCheckedAt96Size32

private theorem right23SideCheckedAt128Size64 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right23SideCheckedAt128Size32 right23SideCheckedAt160Size32

private theorem right23SideCheckedAt192Size60 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 192 60 = true :=
  @audit_join _ 192 32 28 right23SideCheckedAt192Size32 right23SideCheckedAt224Size28

private theorem right23SideCheckedAt0Size128 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right23SideCheckedAt0Size64 right23SideCheckedAt64Size64

private theorem right23SideCheckedAt128Size124 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 128 124 = true :=
  @audit_join _ 128 64 60 right23SideCheckedAt128Size64 right23SideCheckedAt192Size60

private theorem right23SideCheckedAt0Size252 : audit (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) 0 252 = true :=
  @audit_join _ 0 128 124 right23SideCheckedAt0Size128 right23SideCheckedAt128Size124

theorem right23SideChecked : ∀ i < right23Cache.portBook.size, (SideCache.validAt right23Sides right23Crossing right23Layout right23Cache) i = true :=
  fun i hi => audit_at right23SideCheckedAt0Size252 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right24SideCheckedAt0 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 0 16 = true := by decide +kernel

private theorem right24SideCheckedAt16 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 16 16 = true := by decide +kernel

private theorem right24SideCheckedAt32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 32 16 = true := by decide +kernel

private theorem right24SideCheckedAt48 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 48 16 = true := by decide +kernel

private theorem right24SideCheckedAt64 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 64 16 = true := by decide +kernel

private theorem right24SideCheckedAt80 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 80 16 = true := by decide +kernel

private theorem right24SideCheckedAt96 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 96 16 = true := by decide +kernel

private theorem right24SideCheckedAt112 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 112 16 = true := by decide +kernel

private theorem right24SideCheckedAt128 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 128 16 = true := by decide +kernel

private theorem right24SideCheckedAt144 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 144 16 = true := by decide +kernel

private theorem right24SideCheckedAt160 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 160 16 = true := by decide +kernel

private theorem right24SideCheckedAt176 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 176 16 = true := by decide +kernel

private theorem right24SideCheckedAt192 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 192 16 = true := by decide +kernel

private theorem right24SideCheckedAt208 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 208 16 = true := by decide +kernel

private theorem right24SideCheckedAt224 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 224 16 = true := by decide +kernel

private theorem right24SideCheckedAt240 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 240 16 = true := by decide +kernel

private theorem right24SideCheckedAt256 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 256 6 = true := by decide +kernel

private theorem right24SideCheckedAt0Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right24SideCheckedAt0 right24SideCheckedAt16

private theorem right24SideCheckedAt32Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right24SideCheckedAt32 right24SideCheckedAt48

private theorem right24SideCheckedAt64Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right24SideCheckedAt64 right24SideCheckedAt80

private theorem right24SideCheckedAt96Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right24SideCheckedAt96 right24SideCheckedAt112

private theorem right24SideCheckedAt128Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right24SideCheckedAt128 right24SideCheckedAt144

private theorem right24SideCheckedAt160Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right24SideCheckedAt160 right24SideCheckedAt176

private theorem right24SideCheckedAt192Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right24SideCheckedAt192 right24SideCheckedAt208

private theorem right24SideCheckedAt224Size32 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right24SideCheckedAt224 right24SideCheckedAt240

private theorem right24SideCheckedAt0Size64 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right24SideCheckedAt0Size32 right24SideCheckedAt32Size32

private theorem right24SideCheckedAt64Size64 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right24SideCheckedAt64Size32 right24SideCheckedAt96Size32

private theorem right24SideCheckedAt128Size64 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right24SideCheckedAt128Size32 right24SideCheckedAt160Size32

private theorem right24SideCheckedAt192Size64 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right24SideCheckedAt192Size32 right24SideCheckedAt224Size32

private theorem right24SideCheckedAt0Size128 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right24SideCheckedAt0Size64 right24SideCheckedAt64Size64

private theorem right24SideCheckedAt128Size128 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right24SideCheckedAt128Size64 right24SideCheckedAt192Size64

private theorem right24SideCheckedAt0Size256 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right24SideCheckedAt0Size128 right24SideCheckedAt128Size128

private theorem right24SideCheckedAt0Size262 : audit (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) 0 262 = true :=
  @audit_join _ 0 256 6 right24SideCheckedAt0Size256 right24SideCheckedAt256

theorem right24SideChecked : ∀ i < right24Cache.portBook.size, (SideCache.validAt right24Sides right24Crossing right24Layout right24Cache) i = true :=
  fun i hi => audit_at right24SideCheckedAt0Size262 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
