import Submission.Lib.CuspVelocity
namespace Submission.Lib.HeckeCuspDisk
open PowerSeries
open scoped PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspVelocity
open CategoryTheory
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
/-- Substitute q = ξ z^k and apply e to the coefficients. -/
def branch (e : R →+* S) (k : ℕ) (hk : k ≠ 0) (ξ : S) : R⟦X⟧ →+* S⟦X⟧ :=
  (expand k hk).toRingHom.comp ((rescale ξ).comp (PowerSeries.map e))
theorem coeff_branch_mul (e : R →+* S) (k : ℕ) (hk : k ≠ 0) (ξ : S) (g : R⟦X⟧) (j : ℕ) :
    coeff (k*j) (branch e k hk ξ g) = ξ^j * e (coeff j g) := by
  simp [branch, coeff_expand_mul]
theorem coeff_branch_of_not_dvd (e : R →+* S) (k : ℕ) (hk : k ≠ 0) (ξ : S) (g : R⟦X⟧)
    {j : ℕ} (hj : ¬ k ∣ j) : coeff j (branch e k hk ξ g) = 0 :=
  coeff_expand_of_not_dvd k hk _ hj
theorem branch_C (e : R →+* S) (k : ℕ) (hk : k ≠ 0) (ξ : S) (r : R) :
    branch e k hk ξ (C r) = C (e r) := by
  change expand k hk (rescale ξ (PowerSeries.map e (C r))) = _
  rw [map_C, show rescale ξ (C (e r)) = C (e r) from by
    ext j
    cases j <;> simp [coeff_C]]
  exact (expand k hk).commutes _
theorem coeff_euler (g : R⟦X⟧) (j : ℕ) :
    coeff j (X * derivative g) = (j : R) * coeff j g := by
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ j => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
/-- The logarithmic derivative of a ramified monomial substitution. -/
theorem euler_branch (e : R →+* S) (k : ℕ) (hk : k ≠ 0) (ξ : S) (g : R⟦X⟧) :
    X * derivative (branch e k hk ξ g) =
      C (k : S) * branch e k hk ξ (X * derivative g) := by
  ext j
  rw [coeff_euler, coeff_C_mul]
  by_cases hj : k ∣ j
  · obtain ⟨s, rfl⟩ := hj
    rw [coeff_branch_mul, coeff_branch_mul, coeff_euler]
    rw [map_mul, map_natCast, Nat.cast_mul]
    ring
  · rw [coeff_branch_of_not_dvd _ _ _ _ _ hj, coeff_branch_of_not_dvd _ _ _ _ _ hj,
      mul_zero, mul_zero]
/-- Change coefficients on dual numbers and scale their nilpotent parts. -/
def weightedJet (φ : R →+* S) (w : S) : DualNumber R →+* DualNumber S where
  toFun x := ⟨φ x.fst, w * φ x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' x y := TrivSqZeroExt.ext (map_add ..) (by
    change w * φ (x.snd + y.snd) = w * φ x.snd + w * φ y.snd
    rw [map_add, mul_add])
  map_mul' x y := TrivSqZeroExt.ext (map_mul ..) (by
    change w * φ (x.fst * y.snd + x.snd * y.fst) =
      φ x.fst * (w * φ y.snd) + (w * φ x.snd) * φ y.fst
    simp only [map_add, map_mul]
    ring)
def eulerJet : R⟦X⟧ →+* DualNumber R⟦X⟧ :=
  (weightedJet (RingHom.id _) X).comp taylorJet
theorem eulerJet_branch (e : R →+* S) (k : ℕ) (hk : k ≠ 0) (ξ : S) :
    eulerJet.comp (branch e k hk ξ) =
      (weightedJet (branch e k hk ξ) (C (k : S) * branch e k hk ξ X)).comp taylorJet := by
  apply RingHom.ext
  intro g
  refine TrivSqZeroExt.ext rfl ?_
  change X * derivative _ = (_ * _) * _
  rw [euler_branch, map_mul, mul_assoc]
  rfl
/-- Integral logarithmic expansion before reducing at the special cusp. -/
def integralExpansion {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (u : J.group.X.left.presheaf.stalk (origin J)) : PowerSeries BaseRing :=
  X * (velocityGerm a u).snd
theorem reduce_integralExpansion {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (u : J.group.X.left.presheaf.stalk (origin J)) :
    PowerSeries.map (cuspScalar p) (integralExpansion a u) = invariantExpansion a u := by
  simp [integralExpansion, invariantExpansion]
end
end Submission.Lib.HeckeCuspDisk
