-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedProducts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProducts

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedProducts.lean. -/

/-! A geometric product is required only at the physical hits in a Schur
update. Reading the complete payload at a hit gives an integer multiplication
table, and the colored equations certify its interpretation. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Products

private def key (a b c d e : ℕ) := (((a*256+b)*256+c)*128+d)*128+e

private def findWord (s : Stage) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i =>
    let v := entry s.slots i
    if v = 0 then 0 else if v % 1099511627776 = k+1 then v >>> 40
    else findWord s k n ((i+1) % 2^s.bits)

def wordAt (s : Stage) (k : ℕ) : ℕ :=
  let h := (k * 11400714819323198485) % 18446744073709551616
  findWord s k (2^s.bits) ((h >>> (64-s.bits)) % 2^s.bits)

def recorded (s : Stage) : Mult := fun a b c d e => unpack (wordAt s (key a b c d e))

def readsSlot (s : Stage) (i : ℕ) : Bool :=
  let v := entry s.slots i
  v == 0 || wordAt s (v % 1099511627776 - 1) == v >>> 40

private theorem unpack_key (k : ℕ) :
    key (k / 1073741824) (k / 4194304 % 256) (k / 16384 % 256) (k / 128 % 128) (k % 128) = k := by
  unfold key
  omega

theorem slot_recorded (s : Stage) (i : ℕ) (h : readsSlot s i = true) :
    slotCheck s (recorded s) i = true := by
  by_cases hz : entry s.slots i = 0
  · simp only [slotCheck,hz,ite_true]
  · have he : wordAt s (entry s.slots i % 1099511627776 - 1) = entry s.slots i >>> 40 := by
      simpa only [readsSlot,Bool.or_eq_true,beq_iff_eq,or_iff_right hz] using h
    simp only [slotCheck,hz,ite_false,recorded,unpack_key,he,decide_true]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Products
