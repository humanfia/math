import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

set_option warningAsError false

noncomputable section

open scoped BigOperators

namespace NewtonIdentityGeneric

variable {R σ : Type*} [CommRing R] [Fintype σ]

def elementaryValue (f : σ → R) (k : Nat) : R :=
  ((Finset.univ : Finset σ).val.map f).esymm k

def powerSumValue (f : σ → R) (k : Nat) : R :=
  ∑ i : σ, f i ^ k

theorem sum_antidiagonal_lt_eq_sum_range
    (F : Nat × Nat → R) (k : Nat) :
    ∑ a ∈ Finset.antidiagonal k with a.1 < k, F a =
      ∑ h ∈ Finset.range k, F (k - (h + 1), h + 1) := by
  classical
  apply Finset.sum_bij (fun a _ha ↦ a.2 - 1)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    simp only [Finset.mem_range]
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha₁ ha₂
    apply Prod.ext <;> omega
  · intro h hh
    simp only [Finset.mem_range] at hh
    refine ⟨(k - (h + 1), h + 1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal]
      omega
    · omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    apply congrArg F
    apply Prod.ext
    · change a.1 = k - ((a.2 - 1) + 1)
      omega
    · change a.2 = (a.2 - 1) + 1
      omega

theorem neg_one_newton_sign (k h : Nat) (hh : h < k) :
    (-1 : R) ^ (k + 1) * (-1 : R) ^ (k - (h + 1)) = (-1 : R) ^ h := by
  rw [← pow_add]
  have hexp : k + 1 + (k - (h + 1)) =
      2 * (k - (h + 1) + 1) + h := by
    omega
  rw [hexp, pow_add, pow_mul]
  norm_num

theorem newton_antidiagonal (f : σ → R) (k : Nat) :
    (k : R) * elementaryValue f k =
      (-1 : R) ^ (k + 1) *
        ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1 : R) ^ a.1 * elementaryValue f a.1 * powerSumValue f a.2 := by
  have h := congrArg (MvPolynomial.aeval f)
    (MvPolynomial.mul_esymm_eq_sum σ R k)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at h
  simp_rw [MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  simp only [MvPolynomial.psum, MvPolynomial.aeval_sum, map_pow,
    MvPolynomial.aeval_X] at h
  simpa only [elementaryValue, powerSumValue] using h

theorem newton_range (f : σ → R) (k : Nat) :
    (k : R) * elementaryValue f k =
      ∑ h ∈ Finset.range k,
        (-1 : R) ^ h * elementaryValue f (k - (h + 1)) *
          powerSumValue f (h + 1) := by
  rw [newton_antidiagonal f k,
    sum_antidiagonal_lt_eq_sum_range
      (fun a ↦ (-1 : R) ^ a.1 * elementaryValue f a.1 *
        powerSumValue f a.2) k,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' : h < k := Finset.mem_range.mp hh
  change (-1 : R) ^ (k + 1) *
      ((-1 : R) ^ (k - (h + 1)) * elementaryValue f (k - (h + 1)) *
        powerSumValue f (h + 1)) =
    (-1 : R) ^ h * elementaryValue f (k - (h + 1)) *
      powerSumValue f (h + 1)
  have hsign := neg_one_newton_sign (R := R) k h hh'
  calc
    (-1 : R) ^ (k + 1) *
        ((-1 : R) ^ (k - (h + 1)) * elementaryValue f (k - (h + 1)) *
          powerSumValue f (h + 1)) =
      (((-1 : R) ^ (k + 1) * (-1 : R) ^ (k - (h + 1))) *
        elementaryValue f (k - (h + 1))) * powerSumValue f (h + 1) := by ring
    _ = (-1 : R) ^ h * elementaryValue f (k - (h + 1)) *
        powerSumValue f (h + 1) := by rw [hsign]

end NewtonIdentityGeneric
