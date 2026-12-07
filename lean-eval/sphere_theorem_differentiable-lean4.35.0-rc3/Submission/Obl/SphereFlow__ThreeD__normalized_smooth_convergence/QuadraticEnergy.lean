import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EnergyEstimates

/-! Young's inequality turns quadratic tensor reactions into lower-order forcing. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

def positiveAntidiagonal (k : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal k).filter (fun p => 0 < p.1 ∧ 0 < p.2)

noncomputable def derivativeMagnitude (C : ℝ) (E : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then C else Real.sqrt (E n)

theorem derivativeMagnitude_nonneg {C : ℝ} (hC : 0 ≤ C) (E : ℕ → ℝ) (n : ℕ) :
    0 ≤ derivativeMagnitude C E n := by
  unfold derivativeMagnitude
  split_ifs
  · exact hC
  · exact Real.sqrt_nonneg _

theorem magnitude_convolution_eq {k : ℕ} (hk : 0 < k) (C : ℝ) (E : ℕ → ℝ) :
    (∑ p ∈ antidiagonal k, derivativeMagnitude C E p.1 * derivativeMagnitude C E p.2) =
      2*C*Real.sqrt (E k) + ∑ p ∈ positiveAntidiagonal k, Real.sqrt (E p.1) * Real.sqrt (E p.2) := by
  have he : antidiagonal k = insert (0,k) (insert (k,0) (positiveAntidiagonal k)) := by
    ext ⟨i,j⟩
    simp only [positiveAntidiagonal, mem_filter, HasAntidiagonal.mem_antidiagonal, mem_insert, Prod.mk.injEq]
    omega
  have hn1 : (k,0) ∉ positiveAntidiagonal k := by simp [positiveAntidiagonal]
  have hn2 : (0,k) ∉ insert (k,0) (positiveAntidiagonal k) := by
    simp [positiveAntidiagonal, ne_of_gt hk, (ne_of_gt hk).symm]
  rw [he, sum_insert hn2, sum_insert hn1]
  have hs : (∑ p ∈ positiveAntidiagonal k, derivativeMagnitude C E p.1 * derivativeMagnitude C E p.2) =
      ∑ p ∈ positiveAntidiagonal k, Real.sqrt (E p.1) * Real.sqrt (E p.2) := by
    apply sum_congr rfl
    intro p hp
    have h := (mem_filter.mp hp).2
    simp only [derivativeMagnitude, if_neg (ne_of_gt h.1), if_neg (ne_of_gt h.2)]
  rw [hs]
  simp only [derivativeMagnitude, ite_true, if_neg (ne_of_gt hk)]
  ring

theorem positiveAntidiagonal_sum_nonneg (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) (k : ℕ) :
    0 ≤ ∑ p ∈ positiveAntidiagonal k, E p.1 * E p.2 :=
  sum_nonneg (fun p _ => mul_nonneg (hE p.1) (hE p.2))

theorem lower_sqrt_convolution_sq_le
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) (k : ℕ) :
    (∑ p ∈ positiveAntidiagonal k, Real.sqrt (E p.1) * Real.sqrt (E p.2))^2 ≤
      (k+1:ℝ) * ∑ p ∈ positiveAntidiagonal k, E p.1 * E p.2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (positiveAntidiagonal k)
    (fun p => Real.sqrt (E p.1) * Real.sqrt (E p.2)) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (hE _)] at h
  have hc : ((positiveAntidiagonal k).card : ℝ) ≤ (k+1:ℝ) := by
    have hc := card_le_card (filter_subset (fun p : ℕ × ℕ => 0 < p.1 ∧ 0 < p.2) (antidiagonal k))
    rw [Nat.card_antidiagonal] at hc
    exact_mod_cast hc
  exact h.trans (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hc
    (positiveAntidiagonal_sum_nonneg E hE k)))

theorem young_sqrt_product {E r L : ℝ} (hE : 0 ≤ E) (hr : 0 < r) :
    2 * Real.sqrt E * L ≤ E/r + r*L^2 := by
  apply (mul_le_mul_iff_right₀ hr).mp
  have hs := sq_nonneg (Real.sqrt E-r*L)
  have he := Real.sq_sqrt hE
  calc
    r*(2*Real.sqrt E*L) ≤ E+r^2*L^2 := by nlinarith
    _ = r*(E/r+r*L^2) := by field_simp [ne_of_gt hr]

theorem energy_inequality_with_quadratic_source
    {κ : Type*} [Fintype κ] (u J : κ → ℝ) (G : κ → κ → ℝ)
    {e H K C D L r : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L) (hr : 0 < r)
    (he : e = 2*(∑ a, J a*u a) + bundlePair G u u - 2*H)
    (hJ : ∀ a, |J a| ≤ K*(2*C*Real.sqrt (arraySqNorm u)+L))
    (hG : ∀ a b, |G a b| ≤ D) :
    e ≤ ((4*Fintype.card κ:ℝ)*K*C + Fintype.card κ*K/r + (Fintype.card κ:ℝ)^2*D)*arraySqNorm u +
      Fintype.card κ*K*r*L^2 - 2*H := by
  have hE := arraySqNorm_nonneg u
  have hroot := Real.sqrt_nonneg (arraySqNorm u)
  have hcoeff : 0 ≤ K*(2*C*Real.sqrt (arraySqNorm u)+L) := by positivity
  have hp := (le_abs_self (∑ a, J a*u a)).trans (abs_sum_le_card_bound (fun a => J a*u a)
    (K*(2*C*Real.sqrt (arraySqNorm u)+L)*Real.sqrt (arraySqNorm u)) (fun a => by
      rw [abs_mul]
      exact mul_le_mul (hJ a) (abs_array_component_le_sqrt u a) (abs_nonneg _) hcoeff))
  have hg := (le_abs_self (bundlePair G u u)).trans (abs_bundlePair_le_component_bound G u hD hG)
  have hy := mul_le_mul_of_nonneg_left (young_sqrt_product (L := L) hE hr)
    (mul_nonneg (by positivity : (0:ℝ) ≤ Fintype.card κ) hK)
  ring_nf at hp
  rw [Real.sq_sqrt hE] at hp
  rw [he]
  simp only [div_eq_mul_inv] at hy ⊢
  nlinarith only [hp, hg, hy]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
