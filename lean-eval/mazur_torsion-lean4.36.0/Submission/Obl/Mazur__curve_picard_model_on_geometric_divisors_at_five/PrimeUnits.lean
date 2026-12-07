import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Tactic
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PrimeUnits
open scoped nonZeroDivisors
noncomputable section
variable {A S F : Type*} [CommRing A] [IsDomain A] [CommRing S] [Algebra A S]
theorem units_away {p : A} (hp : Prime p) [IsLocalization.Away p S] (u : Sˣ) :
    ∃ (k : ℤ) (v : Aˣ), u = Units.map (algebraMap A S).toMonoidHom v *
      (IsLocalization.Away.algebraMap_isUnit (S := S) p).unit ^ k := by
  let g := algebraMap A S
  let t := (IsLocalization.Away.algebraMap_isUnit (S := S) p).unit
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj p (u : S)
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj p (↑u⁻¹ : S)
  have hinj := IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hp.ne_zero)
  have he : p ^ (m + n) = a * b := by
    apply hinj
    rw [map_mul, ← ha, ← hb, map_pow, pow_add]
    simp [mul_mul_mul_comm (u : S) _ (↑u⁻¹ : S)]
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp _).mp (Dvd.intro b he.symm)
  obtain ⟨v, hv⟩ := hi.symm
  refine ⟨(i : ℤ) - m, v, ?_⟩
  have heq : u * t ^ m = Units.map g.toMonoidHom v * t ^ i := by
    apply Units.ext
    change (u : S) * g p ^ m = g (v : A) * g p ^ i
    rw [ha, ← hv, map_mul, map_pow, mul_comm]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc, ← heq, mul_inv_cancel_right]
variable [Field F] [Algebra A F]
omit [IsDomain A] in
/-- A nonzero nonunit acquires a unit power in the original ring only
at exponent zero. -/
theorem exp_zero_of_unit {p : A} (hp : ¬ IsUnit p) (hinj : Function.Injective (algebraMap A F))
    (t : Fˣ) (ht : t.val = algebraMap A F p) (k : ℤ)
    (hk : t ^ k ∈ (Units.map (algebraMap A F).toMonoidHom).range) : k = 0 := by
  have natural (n : ℕ) (h : t ^ n ∈ (Units.map (algebraMap A F).toMonoidHom).range) : n = 0 := by
    obtain ⟨u, hu⟩ := h
    have he : u.val = p ^ n := by
      apply hinj
      rw [map_pow, ← ht]
      exact congrArg Units.val hu
    exact of_not_not (fun hn => hp ((isUnit_pow_iff hn).mp (he ▸ u.isUnit)))
  cases k with
  | ofNat n => exact congrArg Int.ofNat (natural n (by simpa using hk))
  | negSucc n =>
    have h := (Units.map (algebraMap A F).toMonoidHom).range.inv_mem hk
    have : n + 1 = 0 := natural _ (by simpa using h)
    omega
end
end PrimeUnits
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
