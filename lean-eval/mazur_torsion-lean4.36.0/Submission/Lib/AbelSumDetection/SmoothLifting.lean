import Submission.Lib.AbelSumDetection.Difference
namespace Submission.Lib.AbelSumDetection
open AlgebraicGeometry CategoryTheory IsLocalRing
open Submission.Lib.ModularCuspChart
noncomputable section
/-- All ring maps out of the rationals integral at five coincide. A reduced
denominator is already invertible in the subring. -/
theorem baseHom_ext {T : Type*} [CommRing T] (f g : BaseRing →+* T) : f = g := by
  ext r
  let q : ℚ := r
  have hd : (q.den : BaseRing) * r = q.num := Subtype.ext q.den_mul_eq_num
  obtain ⟨a, b, he⟩ := q.isCoprime_num_den
  have hu : IsUnit (q.den : BaseRing) := isUnit_iff_exists_inv.mpr
    ⟨a * r + b, by
      calc
        _ = a * ((q.den : BaseRing) * r) + b * q.den := by ring
        _ = 1 := by rw [hd]; exact_mod_cast he⟩
  have hn : IsUnit (q.den : T) := by simpa using hu.map f
  apply hn.mul_left_cancel
  have hf := congrArg f hd
  have hg := congrArg g hd
  simp only [map_mul, map_natCast, map_intCast] at hf hg
  exact hf.trans hg.symm
theorem spec_base_ext {T : Type} [CommRing T] (f g : Spec (.of T) ⟶ base) : f = g :=
  Spec.homEquivRingHom.injective (baseHom_ext _ _)
end
end Submission.Lib.AbelSumDetection
