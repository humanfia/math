-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProducts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookup
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ProductWords

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskProducts.lean. -/

/-! The vertical product slots used in the sparse Schur replay of o059/x0206
(DiskSchur/Packed.lean, ef66185). Each slot identifies both full source dot
masks and all three boundary matchings. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
namespace Products

abbrev Mult := ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℤ)

def mult (s : Stage) : Mult := fun a b c d e =>
  let shape := composition s.width (entry s.patterns a) (entry s.patterns b) (entry s.patterns c)
  (shape.apply d e 0).map Prod.snd

def fast (s : Stage) : Mult := fun a b c d e =>
  let shape := composition s.width (entry s.patterns a) (entry s.patterns b) (entry s.patterns c)
  Parity.product shape d e

theorem fast_eq (s : Stage) : fast s = mult s := by
  funext a b c d e
  exact (Parity.product_eq _ _ _).trans (Parity.coefficients_eq_apply _ _ _ rfl)

def unpack (w : ℕ) := DiskSchur.unpackProduct w

def slotCheck (s : Stage) (f : Mult) (i : ℕ) : Bool :=
  let v := entry s.slots i
  let k := v % 1099511627776 - 1
  if v = 0 then true else decide (unpack (v >>> 40) =
    f (k / 1073741824) (k / 4194304 % 256) (k / 16384 % 256) (k / 128 % 128) (k % 128))

theorem slots_of_audit (s : Stage) (h : audit (slotCheck s (fast s)) 0 (2^s.bits) = true) :
    ∀ i < 2^s.bits, slotCheck s (mult s) i = true := by
  rw [← fast_eq]
  exact fun i hi => audit_at h (Nat.zero_le _) (by simpa only [Nat.zero_add] using hi)

end Products
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
