import Submission.Lib.LevelThirteenChartPairs
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Polynomial Submission.Lib.LevelThirteenChartPairs
noncomputable section
private abbrev B := Chart ℤ
private abbrev Poly := ℤ[X]
private def a : Poly :=
  X^19 + 3*X^18 + 2*X^17 + 5*X^16 + 21*X^15 + 20*X^14 + 10*X^13 +
  51*X^12 + 66*X^11 + 16*X^10 + 52*X^9 + 92*X^8 + 21*X^7 + 21*X^6 +
  55*X^5 + 11*X^4 + 3*X^3 + 12*X^2 + 1
private def q : Poly :=
  X^16 + 2*X^15 + 4*X^13 + 14*X^12 + 4*X^11 + 2*X^10 + 32*X^9 + 18*X^8 -
  8*X^7 + 29*X^6 + 24*X^5 - 10*X^4 + 10*X^3 + 10*X^2 - 4*X + 2
private def p : Poly := 2 * a - hPoly ℤ * q
private lemma norm_certificate : a ^ 2 - hPoly ℤ * a * q - gPoly ℤ * q ^ 2 = -1 := by
  unfold a q hPoly gPoly
  ring
private lemma deg_a : a.natDegree = 19 := by unfold a; compute_degree!
private lemma deg_q : q.natDegree = 16 := by unfold q; compute_degree!
private lemma deg_p : p.natDegree = 19 := by
  unfold p a q hPoly
  ring_nf
  compute_degree!
private def step : Bˣ :=
  Units.mkOfMulEqOne ⟨a, q⟩ ⟨a - p, q⟩ <| by
    apply QuadraticAlgebra.ext
    · change a * (a-p) + gPoly ℤ * q * q = 1
      unfold p
      linear_combination -norm_certificate
    · change a*q + q*(a-p) + (-hPoly ℤ)*q*q = 0
      unfold p
      ring
/-- In the basis 1,step the coefficients of q*z are r(z), z.im. -/
private def r (z : B) : Poly := q * z.re - a * z.im
private lemma norm_in_basis (z : B) :
    r z * (r z + p*z.im) - z.im^2 = q^2 * z.norm := by
  rw [QuadraticAlgebra.norm_def]
  unfold r p
  linear_combination -z.im^2 * norm_certificate
private lemma step_coords (z : B) :
    r (↑step * z) = z.im ∧ (↑step * z : B).im = r z + p*z.im := by
  constructor
  · change q * (a*z.re + gPoly ℤ*q*z.im) -
      a*(a*z.im + q*z.re + (-hPoly ℤ)*q*z.im) = z.im
    linear_combination -z.im * norm_certificate
  · change a*z.im + q*z.re + (-hPoly ℤ)*q*z.im = r z + p*z.im
    unfold r p
    ring
private lemma inv_step_coords (z : B) :
    r (↑step⁻¹ * z) = z.im - p*r z ∧ (↑step⁻¹ * z : B).im = r z := by
  have hz := step_coords ((↑step⁻¹ : B) * z)
  rw [← mul_assoc, Units.mul_inv, one_mul] at hz
  exact ⟨by rw [hz.2, hz.1]; ring, hz.1.symm⟩
private lemma dominant_product {b c t : Poly} (hc : c.natDegree < b.natDegree)
    (ht : b.natDegree ≤ t.natDegree) :
    2 * b.natDegree ≤ (b*t - c^2).natDegree := by
  have hb : b ≠ 0 := by rintro rfl; simp at hc
  have ht' : t ≠ 0 := by rintro rfl; simp at ht; omega
  have hdeg := natDegree_mul hb ht'
  rw [natDegree_sub_eq_left_of_natDegree_lt, hdeg]
  · omega
  · rw [natDegree_pow, hdeg]
    omega
private lemma reduced_degree (b c : Poly)
    (hstep : max b.natDegree c.natDegree ≤ max c.natDegree (b+p*c).natDegree)
    (hinv : max b.natDegree c.natDegree ≤ max (c-p*b).natDegree b.natDegree) :
    2 * max b.natDegree c.natDegree ≤ (b*(b+p*c) - c^2).natDegree := by
  rcases lt_trichotomy b.natDegree c.natDegree with h | h | h
  · rw [max_eq_right h.le, show b*(b+p*c) - c^2 = -(c*(c-p*b) - b^2) by ring,
      natDegree_neg]
    apply dominant_product h
    omega
  · rw [h, max_self]
    by_cases hb : b = 0
    · simp [hb] at h
      omega
    by_cases hc : c = 0
    · simp [hc]
    have hp : p ≠ 0 := by intro hp; simpa [hp] using deg_p
    have hmid := natDegree_mul (mul_ne_zero hp hb) hc
    rw [natDegree_mul hp hb, deg_p, h] at hmid
    have hout := natDegree_sub_le (b^2) (c^2)
    simp only [natDegree_pow, h, max_self] at hout
    rw [show b*(b+p*c) - c^2 = (b^2-c^2) + p*b*c by ring,
      natDegree_add_eq_right_of_natDegree_lt (by omega)]
    omega
  · rw [max_eq_left h.le]
    apply dominant_product h
    omega
private lemma norm_unit_mul_le (v : Bˣ) (w : B) :
    (↑v * w : B).norm.natDegree ≤ w.norm.natDegree := by
  let e := Units.map QuadraticAlgebra.norm v
  have he : (QuadraticAlgebra.norm (v : B)).natDegree = 0 := natDegree_coe_units e
  rw [map_mul]
  exact (natDegree_mul_le).trans (by omega)
/-- A unit can bound both polynomial coordinates once the norm degree is bounded. -/
theorem balance_norm_degree (w : B) (m d : ℕ) (hw : w.norm.natDegree ≤ d + 2*m) :
    ∃ v : Bˣ, max (↑v * w : B).re.natDegree (↑v * w : B).im.natDegree ≤ m+d+19 := by
  let height (v : Bˣ) := max (r (↑v*w)).natDegree (↑v*w : B).im.natDegree
  let v := Function.argmin height
  let z : B := ↑v * w
  have hstep := Function.argmin_le height (step*v)
  have hinv := Function.argmin_le height (step⁻¹*v)
  change max (r z).natDegree z.im.natDegree ≤
    max (r ((↑step * ↑v) * w)).natDegree ((↑step * ↑v) * w : B).im.natDegree at hstep
  change max (r z).natDegree z.im.natDegree ≤
    max (r ((↑step⁻¹ * ↑v) * w)).natDegree ((↑step⁻¹ * ↑v) * w : B).im.natDegree at hinv
  rw [mul_assoc, ← show z = ↑v*w from rfl, (step_coords z).1, (step_coords z).2] at hstep
  rw [mul_assoc, ← show z = ↑v*w from rfl, (inv_step_coords z).1, (inv_step_coords z).2] at hinv
  have hred := reduced_degree _ _ hstep hinv
  rw [norm_in_basis] at hred
  have hN : z.norm.natDegree ≤ d+2*m := (norm_unit_mul_le v w).trans hw
  have hprod := natDegree_mul_le (p := q^2) (q := z.norm)
  rw [natDegree_pow, deg_q] at hprod
  refine ⟨v, max_le ?_ (by change z.im.natDegree ≤ _; omega)⟩
  change z.re.natDegree ≤ _
  by_cases hz : z.re = 0
  · simp [hz]
  have hq : q ≠ 0 := by intro hq; simpa [hq] using deg_q
  have heq : q * z.re = r z + a * z.im := (sub_add_cancel _ _).symm
  have hqr := natDegree_add_le (r z) (a*z.im)
  rw [← heq, natDegree_mul hq hz, deg_q] at hqr
  have hai := natDegree_mul_le (p := a) (q := z.im)
  rw [deg_a] at hai
  omega
/-- Balancing both chart representatives by the same integral unit preserves their
precision and gives a uniform polynomial degree bound at infinity. -/
theorem bounded_chart_pair {I : Ideal Submission.Lib.LevelThirteenDescent.AffineRing}
    {k m : ℕ} {u w : B} (h : ChartPair I k u w m) :
    ∃ u' w' : B, ChartPair I k u' w' m ∧
      max w'.re.natDegree w'.im.natDegree ≤ m + colength I + 19 := by
  obtain ⟨hu, hw, hprim, hmatch, hdegree⟩ := h
  obtain ⟨v, hv⟩ := balance_norm_degree w m (colength I) hdegree
  refine ⟨v*u, v*w, ⟨?_, ?_, hprim ∘ Units.dvd_mul_left.mp, ?_,
    (norm_unit_mul_le v w).trans hdegree⟩, hv⟩
  · rw [map_mul]
    exact I.mul_mem_left _ hu
  · rw [map_mul]
    exact I.mul_mem_left _ hw
  · rw [mul_left_comm (x ^ m), ← mul_sub]
    exact dvd_mul_of_dvd_right hmatch _
end
end Submission.Obl.Mazur__x13_affine_two_separation
