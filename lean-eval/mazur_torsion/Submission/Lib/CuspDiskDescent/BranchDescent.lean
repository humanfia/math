-- Adapted from: here:o017
import Mathlib
namespace Submission.Lib.CuspDiskDescent
open PowerSeries
private theorem coeff_linearization {L : Type*} [CommRing L] (P : Polynomial (PowerSeries L))
    (z w : PowerSeries L) {n : ℕ} (hn : n ≠ 0) :
    coeff n (P.eval (z + X ^ n * w)) =
      (constantCoeff (P.derivative.eval z)) * constantCoeff w + coeff n (P.eval z) := by
  obtain ⟨a, ha⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add z (X ^ n * w)
  have hsq : a * (X ^ n * w) ^ 2 = X ^ (n + n) * (a * w ^ 2) := by rw [pow_add]; ring
  have hlin : P.derivative.eval z * (X ^ n * w) = X ^ n * (P.derivative.eval z * w) := by ring
  rw [← ha, hsq, hlin, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [show ¬n + n ≤ n by omega, coeff_zero_eq_constantCoeff_apply]
/-- A formal branch through a rational simple root has all its coefficients
in the ground field. At degree n the derivative at the special point is the
coefficient of the one unknown term of degree n. -/
theorem powerSeries_descends_of_simple_root {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (P : Polynomial (PowerSeries K)) (v : PowerSeries L) (a : K)
    (ha : constantCoeff v = ι a) (hv : (P.map (PowerSeries.map ι)).eval v = 0)
    (hd : constantCoeff (P.derivative.eval (C a)) ≠ 0) :
    ∃ w : PowerSeries K, PowerSeries.map ι w = v := by
  classical
  suffices H : ∀ n, ∃ k : K, ι k = coeff n v by
    choose k hk using H
    exact ⟨PowerSeries.mk k, PowerSeries.ext fun n => by simpa using hk n⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain rfl | hn := eq_or_ne n 0
    · exact ⟨a, ha.symm.trans (coeff_zero_eq_constantCoeff_apply v).symm⟩
    let w : PowerSeries K := PowerSeries.mk (fun i => if h : i < n then (ih i h).choose else 0)
    let φ := PowerSeries.map ι
    let z := φ w
    have hw (i : ℕ) (hi : i < n) : coeff i z = coeff i v := by
      simpa [z, φ, w, hi] using (ih i hi).choose_spec
    have h0 : constantCoeff w = a := by
      apply ι.injective
      simpa [z, φ, coeff_zero_eq_constantCoeff_apply, ha] using hw 0 (Nat.pos_of_ne_zero hn)
    have hdiv : X ^ n ∣ v - z := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, hw i hi, sub_self]
    obtain ⟨u, hu⟩ := hdiv
    have hzu : z + X ^ n * u = v := by rw [← hu]; ring
    have hnu : coeff n v = constantCoeff u := by
      rw [← hzu, map_add, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
      simp [z, φ, w, coeff_zero_eq_constantCoeff_apply]
    let Q := P.map φ
    have hval (p : Polynomial (PowerSeries K)) : (p.map φ).eval z = φ (p.eval w) := by
      exact Polynomial.eval_map_apply ..
    have hdw : constantCoeff (P.derivative.eval w) = constantCoeff (P.derivative.eval (C a)) := by
      rw [← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply, h0, constantCoeff_C]
    have hder : constantCoeff (Q.derivative.eval z) = ι (constantCoeff (P.derivative.eval (C a))) := by
      rw [show Q.derivative = P.derivative.map φ from Polynomial.derivative_map .., hval]
      change constantCoeff (PowerSeries.map ι _) = _
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hdw]
    have h := coeff_linearization Q z u hn
    rw [hzu, show Q.eval v = 0 from hv, map_zero, hder, hval] at h
    let d := constantCoeff (P.derivative.eval (C a))
    let b := coeff n (P.eval w)
    change 0 = ι d * constantCoeff u + ι b at h
    refine ⟨-b / d, ?_⟩
    have hd' : ι d ≠ 0 := (map_ne_zero ι).mpr hd
    rw [map_div₀, map_neg, hnu, div_eq_iff hd']
    linear_combination h
end Submission.Lib.CuspDiskDescent
