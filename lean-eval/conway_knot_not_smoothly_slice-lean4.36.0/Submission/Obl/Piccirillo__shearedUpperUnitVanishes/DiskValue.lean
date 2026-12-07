-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskValue.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWeightData
import Submission.Obl.Piccirillo__leeBoundariesAreCycles.ColorCube

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskValue.lean. -/

/-! Evaluate the colored coefficients of a disk at the square roots chosen for the frozen Lee differential. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue

open Submission.Obl.Piccirillo__leeBoundariesAreCycles

noncomputable def Weight.value (w : Weight) : ℂ :=
  w.coeff * (2*scale false)^w.white * (2*scale true)^w.black

theorem Weight.value_unit : Weight.unit.value = 1 := by simp [value,unit]
theorem Weight.value_zero : Weight.zero.value = 0 := by simp [value,zero]
theorem Weight.value_mul (w v : Weight) : (w.mul v).value = w.value * v.value := by
  simp only [value,mul,Int.cast_mul,pow_add]
  ring

noncomputable def value {n : ℕ} (φ : Color n) (a b : Matching) (dots : ℕ) : ℂ :=
  (monomial φ a b dots).value

/-- Evaluate the coefficient at one specified source in a sparse incoming row. -/
noncomputable def row (t : Table) (φ : Color t.boundary.length) (a : ℕ) (b : Matching)
    (ts : List Term) : ℂ :=
  (ts.map (fun u => if u.src = a then (u.coeff : ℂ) * value φ (t.vertex a).matching b u.dots else 0)).sum

noncomputable def differential (t : Table) (φ : Color t.boundary.length) (i j : ℕ) : ℂ :=
  row t φ i (t.vertex j).matching (t.incoming j)

noncomputable def marked (t : Table) (φ : Color t.boundary.length) (i : ℕ) : ℂ :=
  row t φ i t.oriented t.mark

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue
