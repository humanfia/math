import Submission.P2M.Context_599cfc04491f456db3ec5a726e691ab3
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

namespace Geometry.Equichordal

private theorem complexSqrt_sq {q : ℂ} :
    (Complex.sqrt q) ^ 2 = q := by
  rw [Complex.sqrt]
  exact Complex.cpow_nat_inv_pow q (by norm_num : (2 : ℕ) ≠ 0)

end Geometry.Equichordal

theorem _root_.P2M_Sol_68b6c24c7251413baa372f1da3680218.solution {O : Plane} {z : AffinePoint}
    (hq : complexSquaredRadius O z ∈ Complex.slitPlane) :
    complexSquaredRadius O (complexEndpointFlip O z) =
      (Complex.sqrt (complexSquaredRadius O z) - 1) ^ 2 := by
  let q : ℂ := complexSquaredRadius O z
  let r : ℂ := Complex.sqrt q
  have hr2 : r ^ 2 = q := complexSqrt_sq
  have hqne : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hrne : r ≠ 0 := by
    intro hr
    rw [hr, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hr2
    exact hqne hr2.symm
  rcases z with ⟨x, y⟩
  dsimp only [complexEndpointFlip, complexSquaredRadius, q, r,
    complexifyPoint, Prod.fst, Prod.snd]
  change
    (x - r⁻¹ * (x - Complex.ofReal (O 0)) -
          Complex.ofReal (O 0)) ^ 2 +
        (y - r⁻¹ * (y - Complex.ofReal (O 1)) -
          Complex.ofReal (O 1)) ^ 2 =
      (r - 1) ^ 2
  have hx : x - r⁻¹ * (x - Complex.ofReal (O 0)) -
      Complex.ofReal (O 0) =
      (1 - r⁻¹) * (x - Complex.ofReal (O 0)) := by ring
  have hy : y - r⁻¹ * (y - Complex.ofReal (O 1)) -
      Complex.ofReal (O 1) =
      (1 - r⁻¹) * (y - Complex.ofReal (O 1)) := by ring
  rw [hx, hy]
  calc
    ((1 - r⁻¹) * (x - Complex.ofReal (O 0))) ^ 2 +
          ((1 - r⁻¹) * (y - Complex.ofReal (O 1))) ^ 2 =
        (1 - r⁻¹) ^ 2 * q := by
      dsimp only [q, complexSquaredRadius, Prod.fst, Prod.snd]
      ring
    _ = (r - 1) ^ 2 := by
      rw [← hr2]
      field_simp [hrne]

