import Submission.Obl.hs304_exponential_trotter_space.Estimates
import Submission.Obl.hs304_exponential_trotter_space.Defs

namespace Submission.Obl.hs304_exponential_trotter_space


variable {G : Type*} [Group G]

/-- Comparison with a common refinement, before substituting curve speeds. -/
theorem norm_refinement_exp (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {a b : G} (ha : l a < R) (hb : l b < R) (n m : ℕ)
    (hmb : (m : ℝ) * l b < R) :
    l (((a ^ m * b ^ m) ^ n)⁻¹ * (a * b) ^ (m * n)) ≤
      (n : ℝ) * (m : ℝ) ^ 2 *
        Real.exp (((n : ℝ) + 1) * (m : ℝ) * max C (2 / R) * (l a + l b)) *
        (C * l a * l b) := by
  let K := max C (2 / R)
  let E := Real.exp (K * (l a + l b))
  have hK : 0 ≤ K := le_trans hC (le_max_left _ _)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr
    (mul_nonneg hK (add_nonneg (apply_nonneg l a) (apply_nonneg l b)))
  have ha' : ConjBound l a⁻¹ (Real.exp (K * l a)) := by
    simpa only [map_inv_eq_map] using conjBound_exp l hR hcomm (g := a⁻¹) (by simpa using ha)
  have hb' : ConjBound l b⁻¹ (Real.exp (K * l b)) := by
    simpa only [map_inv_eq_map] using conjBound_exp l hR hcomm (g := b⁻¹) (by simpa using hb)
  have hcoarse : ConjBound l (a ^ m * b ^ m)⁻¹ (E ^ m) := by
    have h := (hb'.pow (Real.exp_nonneg _) m).mul
      (ha'.pow (Real.exp_nonneg _) m) (pow_nonneg (Real.exp_nonneg _) m)
    convert h using 1
    · simp only [mul_inv_rev, inv_pow]
    · dsimp [E]
      rw [← mul_pow, ← Real.exp_add]
      congr 2
      ring
  have hpow := norm_pow_difference_le l (x := (a * b) ^ m)
    (one_le_pow₀ hE) hcoarse n
  have hblock := norm_reblock_exp l hR hC hcomm ha hb m hmb
  have hblock' : l (((a * b) ^ m)⁻¹ * (a ^ m * b ^ m)) ≤
      (m : ℝ) ^ 2 * E ^ m * (C * l a * l b) := by
    rw [norm_symm]
    simpa only [E, ← Real.exp_nat_mul, mul_assoc] using hblock
  rw [norm_symm] at hpow
  calc
    l (((a ^ m * b ^ m) ^ n)⁻¹ * (a * b) ^ (m * n)) =
        l (((a ^ m * b ^ m) ^ n)⁻¹ * ((a * b) ^ m) ^ n) := by rw [pow_mul]
    _ ≤ (n : ℝ) * (E ^ m) ^ n * l (((a * b) ^ m)⁻¹ * (a ^ m * b ^ m)) := hpow
    _ ≤ (n : ℝ) * (E ^ m) ^ n * ((m : ℝ) ^ 2 * E ^ m * (C * l a * l b)) :=
      mul_le_mul_of_nonneg_left hblock'
        (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (pow_nonneg (le_trans zero_le_one hE) m) n))
    _ = (n : ℝ) * (m : ℝ) ^ 2 *
        Real.exp (((n : ℝ) + 1) * (m : ℝ) * max C (2 / R) * (l a + l b)) *
        (C * l a * l b) := by
      simp only [E, ← Real.exp_nat_mul]
      calc
        _ = (n : ℝ) * (m : ℝ) ^ 2 *
            (Real.exp ((n : ℝ) * ((m : ℝ) * (K * (l a + l b))))) *
              Real.exp ((m : ℝ) * (K * (l a + l b))) * (C * l a * l b) := by ring
        _ = _ := by
          rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
          congr 3
          dsimp [K]
          ring

theorem norm_refinement_le (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {a b : G} {A : ℝ} (hA : 0 ≤ A) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (ha : (n : ℝ) * (m : ℝ) * l a ≤ A)
    (hb : (n : ℝ) * (m : ℝ) * l b ≤ A)
    (hsmall : A / (n : ℝ) < R) :
    l (((a ^ m * b ^ m) ^ n)⁻¹ * (a * b) ^ (m * n)) ≤
      (C * A ^ 2 * Real.exp (4 * max C (2 / R) * A)) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hla := apply_nonneg l a
  have hlb := apply_nonneg l b
  have hma : (m : ℝ) * l a ≤ A / (n : ℝ) := by
    apply (le_div_iff₀ hn').mpr
    nlinarith only [ha]
  have hmb : (m : ℝ) * l b ≤ A / (n : ℝ) := by
    apply (le_div_iff₀ hn').mpr
    nlinarith only [hb]
  have haR : l a < R :=
    (le_mul_of_one_le_left hla hm').trans_lt (hma.trans_lt hsmall)
  have hbR : l b < R :=
    (le_mul_of_one_le_left hlb hm').trans_lt (hmb.trans_lt hsmall)
  have h := norm_refinement_exp l hR hC hcomm haR hbR n m (hmb.trans_lt hsmall)
  let K := max C (2 / R)
  have hK : 0 ≤ K := le_trans hC (le_max_left _ _)
  have hsum0 : 0 ≤ l a + l b := add_nonneg hla hlb
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsum : (n : ℝ) * (m : ℝ) * (l a + l b) ≤ 2 * A := by
    nlinarith only [ha, hb]
  have htime : ((n : ℝ) + 1) * (m : ℝ) * (l a + l b) ≤ 4 * A := by
    have hmul := mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 ≤ 2 * n by linarith)
      (mul_nonneg hm0 hsum0)
    nlinarith only [hmul, hsum]
  have hexp : Real.exp (((n : ℝ) + 1) * (m : ℝ) * K * (l a + l b)) ≤
      Real.exp (4 * K * A) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left htime hK
    nlinarith only [hmul]
  have hprod : ((n : ℝ) * (m : ℝ) * l a) * ((n : ℝ) * (m : ℝ) * l b) ≤ A ^ 2 := by
    simpa only [pow_two] using mul_le_mul ha hb (by positivity) hA
  have hcoeff : (n : ℝ) * (m : ℝ) ^ 2 * (C * l a * l b) ≤ C * A ^ 2 / (n : ℝ) := by
    apply (le_div_iff₀ hn').mpr
    have hmul := mul_le_mul_of_nonneg_left hprod hC
    nlinarith only [hmul]
  calc
    _ ≤ (n : ℝ) * (m : ℝ) ^ 2 *
        Real.exp (((n : ℝ) + 1) * (m : ℝ) * K * (l a + l b)) * (C * l a * l b) := h
    _ = ((n : ℝ) * (m : ℝ) ^ 2 * (C * l a * l b)) *
        Real.exp (((n : ℝ) + 1) * (m : ℝ) * K * (l a + l b)) := by ring
    _ ≤ (C * A ^ 2 / (n : ℝ)) * Real.exp (4 * K * A) :=
      mul_le_mul hcoeff hexp (Real.exp_nonneg _) (by positivity)
    _ = _ := by dsimp [K]; ring

theorem OneParam.map_zero {φ : ℝ → G} (hφ : OneParam φ) : φ 0 = 1 := by
  have h : φ 0 * φ 0 = φ 0 * 1 := by simpa using (hφ 0 0).symm
  exact mul_left_cancel h

theorem OneParam.map_nat_mul {φ : ℝ → G} (hφ : OneParam φ) (t : ℝ) (n : ℕ) :
    φ ((n : ℝ) * t) = φ t ^ n := by
  induction n with
  | zero => simpa using hφ.map_zero
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hφ, ih, pow_succ]

theorem OneParam.div_subdivide {φ : ℝ → G} (hφ : OneParam φ)
    (t : ℝ) (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    φ (t / (n : ℝ)) = φ (t / ((n * m : ℕ) : ℝ)) ^ m := by
  rw [← hφ.map_nat_mul]
  congr 1
  push_cast
  field_simp

theorem trotter_refinement_exp (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    (p q : ℝ → G) (hp₀ : OneParam p) (hq₀ : OneParam q) (t : ℝ)
    (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (ha : l (p (t / ((n * m : ℕ) : ℝ))) < R)
    (hb : l (q (t / ((n * m : ℕ) : ℝ))) < R)
    (hmb : (m : ℝ) * l (q (t / ((n * m : ℕ) : ℝ))) < R) :
    l ((trotter p q t n)⁻¹ * trotter p q t (n * m)) ≤
      (n : ℝ) * (m : ℝ) ^ 2 *
        Real.exp (((n : ℝ) + 1) * (m : ℝ) * max C (2 / R) *
          (l (p (t / ((n * m : ℕ) : ℝ))) +
            l (q (t / ((n * m : ℕ) : ℝ))))) *
        (C * l (p (t / ((n * m : ℕ) : ℝ))) *
          l (q (t / ((n * m : ℕ) : ℝ)))) := by
  have h := norm_refinement_exp l hR hC hcomm ha hb n m hmb
  convert h using 1
  dsimp [trotter]
  rw [hp₀.div_subdivide t n m hn hm, hq₀.div_subdivide t n m hn hm, Nat.mul_comm m n]

theorem trotter_refinement_le (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    (p q : ℝ → G) (hp₀ : OneParam p) (hq₀ : OneParam q) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ t : ℝ, l (p t) ≤ L * |t|)
    (hq : ∀ t : ℝ, l (q t) ≤ L * |t|)
    (t : ℝ) {A : ℝ} (hA : 0 ≤ A) (ht : L * |t| ≤ A)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hsmall : A / (n : ℝ) < R) :
    l ((trotter p q t n)⁻¹ * trotter p q t (n * m)) ≤
      (C * A ^ 2 * Real.exp (4 * max C (2 / R) * A)) / (n : ℝ) := by
  let u := t / ((n * m : ℕ) : ℝ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htime : (n : ℝ) * (m : ℝ) * (L * |u|) = L * |t| := by
    dsimp [u]
    rw [abs_div]
    simp only [Nat.cast_mul, abs_mul, abs_of_pos hn', abs_of_pos hm']
    field_simp
  have hpa : (n : ℝ) * (m : ℝ) * l (p u) ≤ A := by
    calc
      _ ≤ (n : ℝ) * (m : ℝ) * (L * |u|) :=
        mul_le_mul_of_nonneg_left (hp u) (by positivity)
      _ = L * |t| := htime
      _ ≤ A := ht
  have hqa : (n : ℝ) * (m : ℝ) * l (q u) ≤ A := by
    calc
      _ ≤ (n : ℝ) * (m : ℝ) * (L * |u|) :=
        mul_le_mul_of_nonneg_left (hq u) (by positivity)
      _ = L * |t| := htime
      _ ≤ A := ht
  have h := norm_refinement_le l hR hC hcomm hA n m hn hm hpa hqa hsmall
  convert h using 1
  dsimp [trotter, u]
  rw [hp₀.div_subdivide t n m (Nat.ne_of_gt hn) (Nat.ne_of_gt hm),
    hq₀.div_subdivide t n m (Nat.ne_of_gt hn) (Nat.ne_of_gt hm), Nat.mul_comm m n]

theorem trotter_cauchy_estimate (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    (p q : ℝ → G) (hp₀ : OneParam p) (hq₀ : OneParam q) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ t : ℝ, l (p t) ≤ L * |t|)
    (hq : ∀ t : ℝ, l (q t) ≤ L * |t|)
    (t : ℝ) {A : ℝ} (hA : 0 ≤ A) (ht : L * |t| ≤ A)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hsmalln : A / (n : ℝ) < R) (hsmallm : A / (m : ℝ) < R) :
    l ((trotter p q t n)⁻¹ * trotter p q t m) ≤
      (C * A ^ 2 * Real.exp (4 * max C (2 / R) * A)) / (n : ℝ) +
      (C * A ^ 2 * Real.exp (4 * max C (2 / R) * A)) / (m : ℝ) := by
  calc
    _ ≤ l ((trotter p q t n)⁻¹ * trotter p q t (n * m)) +
        l ((trotter p q t (n * m))⁻¹ * trotter p q t m) := norm_triangle l _ _ _
    _ ≤ _ := by
      apply add_le_add
      · exact trotter_refinement_le l hR hC hcomm p q hp₀ hq₀ hL hp hq t hA ht n m hn hm hsmalln
      · rw [norm_symm, Nat.mul_comm n m]
        exact trotter_refinement_le l hR hC hcomm p q hp₀ hq₀ hL hp hq t hA ht m n hm hn hsmallm

end Submission.Obl.hs304_exponential_trotter_space
