import Submission.Obl.Configuration__existsPoweredPairDirection.Boundary
import Submission.Obl.Disk__smoothFramedLoopRepresentative.Approximation

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Submission.Lib TetrahedronIntegral TetrahedronDegree
open NormedSpace Set Metric Filter Topology
open scoped ContDiff Quaternion

noncomputable section

abbrev coord := Quaternion.linearIsometryEquivTuple

/-- Unnormalized power, smooth even at a zero of the boundary field. -/
def rawPower (d : ℕ) (x : E) : E := coord ((coord.symm x) ^ d)

theorem smooth_rawPower (d : ℕ) : ContDiff ℝ ∞ (rawPower d) :=
  coord.toContinuousLinearEquiv.contDiff.comp (coord.symm.toContinuousLinearEquiv.contDiff.pow d)

theorem norm_rawPower (d : ℕ) (x : E) : ‖rawPower d x‖ = ‖x‖ ^ d := by
  rw [rawPower, coord.norm_map, norm_pow, coord.symm.norm_map]

theorem rawPower_neg (d : ℕ) (hd : Even d) (x : E) : rawPower d (-x) = rawPower d x := by
  rw [rawPower, map_neg, hd.neg_pow]
  rfl

theorem poweredDirection_eq (d : ℕ) (x : E) :
    poweredDirection d x = rawPower d (normalize x) := rfl

theorem normalize_rawPower (d : ℕ) (x : E) :
    normalize (rawPower d x) = poweredDirection d x := by
  rw [poweredDirection_eq, NormedSpace.normalize, norm_rawPower, rawPower, rawPower,
    ← map_smul, ← inv_pow]
  change coord ((‖x‖⁻¹ ^ d) • (coord.symm x) ^ d) = coord ((coord.symm (‖x‖⁻¹ • x)) ^ d)
  rw [map_smul coord.symm, smul_pow]

theorem poweredDirection_smul (d : ℕ) {r : ℝ} (hr : 0 < r) (x : E) :
    poweredDirection d (r • x) = poweredDirection d x := by
  simp only [poweredDirection_eq, normalize_smul_of_pos hr]

theorem poweredDirection_rawPower {d : ℕ} {x : E} (h : ‖x‖ = 1) :
    poweredDirection d x = rawPower d x := by
  rw [poweredDirection_eq, NormedSpace.normalize, h, inv_one, one_smul]

theorem poweredDirection_norm {d : ℕ} {x : E} (h : x ≠ 0) :
    ‖poweredDirection d x‖ = 1 := by
  rw [poweredDirection_eq, norm_rawPower, norm_normalize h, one_pow]

theorem rawPower_mul (n d : ℕ) (x : E) : rawPower n (rawPower d x) = rawPower (d*n) x := by
  simp [rawPower, pow_mul]

end
end Submission.Obl.Configuration__existsPoweredPairDirection
