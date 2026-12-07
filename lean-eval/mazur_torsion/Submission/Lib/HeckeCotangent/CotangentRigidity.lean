import Mathlib
namespace Submission.Lib.HeckeCotangent
open IsLocalRing
private theorem map_pow_congr {R : Type*} [CommRing R] (I : Ideal R) (d : R →+* R) (c : R)
    (hd : ∀ x ∈ I, d x - c*x ∈ I^2) (n : ℕ) :
    ∀ x ∈ I^(n+1), d x - c^(n+1)*x ∈ I^(n+2) := by
  have preserves (x : R) (hx : x ∈ I) : d x ∈ I := by
    simpa using I.add_mem (Ideal.pow_le_self two_ne_zero (hd x hx)) (I.mul_mem_left c hx)
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    intro x hx
    rw [pow_succ I (n+1)] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have h1 := Ideal.mul_mem_mul (ih a ha) (preserves b hb)
      have h2 := Ideal.mul_mem_mul ((I^(n+1)).mul_mem_left (c^(n+1)) ha) (hd b hb)
      rw [← pow_succ] at h1
      change _ ∈ I^(n+1) * I^2 at h2
      rw [← pow_add] at h2
      convert (I^(n+3)).add_mem h1 h2 using 1
      rw [map_mul, pow_succ c (n+1)]
      ring
    · intro a b ha hb
      simpa only [map_add, mul_add, sub_add_sub_comm] using (I^(n+3)).add_mem ha hb
/-- A homomorphism commuting with a doubling endomorphism and vanishing on
the cotangent space kills the entire maximal ideal of the local ring. -/
theorem eq_zero_on_maximalIdeal_of_commutes_with_doubling {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra ℚ R] (d f : R →+* R)
    (hd : ∀ x ∈ maximalIdeal R, d x - 2*x ∈ maximalIdeal R^2)
    (hf : ∀ x ∈ maximalIdeal R, f x ∈ maximalIdeal R^2)
    (hcomm : Function.Commute f d) :
    ∀ x ∈ maximalIdeal R, f x = 0 := by
  let I := maximalIdeal R
  have deep (k : ℕ) : ∀ x ∈ I, f x ∈ I^(k+2) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      intro x hx
      have hmap : I.map f ≤ I^(k+2) := Ideal.map_le_iff_le_comap.mpr ih
      have hm : (I^2).map f ≤ I^(k+3) := by
        rw [Ideal.map_pow]
        exact (Ideal.pow_right_mono hmap 2).trans ((pow_mul I (k+2) 2) ▸ Ideal.pow_le_pow_right (by omega))
      have h1 := hm (Ideal.mem_map_of_mem f (hd x hx))
      rw [map_sub, map_mul, map_ofNat, hcomm x] at h1
      have h2 := map_pow_congr I d 2 hd (k+1) _ (ih x hx)
      have h3 := (I^(k+3)).sub_mem h1 h2
      have he : (2^(k+2) - 2 : R) * f x ∈ I^(k+3) := by
        convert h3 using 1
        ring
      have hq : (2^(k+2) - 2 : ℚ) ≠ 0 := by
        have h : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
        rw [pow_add]
        linarith
      have hunit : IsUnit (2^(k+2) - 2 : R) := by
        simpa only [map_sub, map_pow, map_ofNat] using (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ R)
      exact ((I^(k+3)).unit_mul_mem_iff_mem hunit).mp he
  intro x hx
  have h : f x ∈ ⨅ k : ℕ, I^k := by
    apply Ideal.mem_iInf.mpr
    intro k
    exact Ideal.pow_le_pow_right (Nat.le_add_right k 2) (deep k x hx)
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing I (maximalIdeal.isMaximal R).ne_top, Ideal.mem_bot] at h
end Submission.Lib.HeckeCotangent
