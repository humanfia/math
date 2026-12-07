import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndpointAnalysis

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Set

/-- A bounded primitive of a relative derivative bound gives a uniform positive
comparison constant. The one-sided derivative at zero is enough. -/
lemma lower_bound_of_relative_derivative
    {q q' A A' : ℝ → ℝ} {T B : ℝ} (hT : 0 < T) (hq : 0 ≤ q 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hA : ∀ t ∈ Ico 0 T, HasDerivWithinAt A (A' t) (Ico 0 T) t)
    (hbound : ∀ t ∈ Ico 0 T, -(A' t * q t) ≤ q' t)
    (hAB : ∀ t ∈ Ico 0 T, A t ≤ B) :
    ∀ t ∈ Ico 0 T, Real.exp (A 0 - B) * q 0 ≤ q t := by
  have hd' (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => Real.exp (A s) * q s)
        (Real.exp (A t) * (q' t + A' t * q t)) (Ico 0 T) t := by
    convert (hA t ht).exp.mul (hd t ht) using 1
    ring
  have hmono : MonotoneOn (fun s => Real.exp (A s) * q s) (Ico 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun t ht => (hd' t ht).continuousWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hbound t (interior_subset ht)])
  intro t ht
  have h := hmono (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl, hT⟩) ht ht.1
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-A t)).le
  have hl : Real.exp (A 0 - A t) * q 0 ≤ q t := by
    simpa only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      neg_add_eq_sub] using hm
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_sub_left (hAB t ht) (A 0))) hq).trans hl

/-- An integrable power bound for relative time derivatives yields a positive
lower bound all the way to the singular time. -/
lemma lower_bound_of_relative_power_derivative
    {q q' : ℝ → ℝ} {T C α : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hα : 0 < α)
    (hq : 0 ≤ q 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hbound : ∀ t ∈ Ico 0 T, |q' t| ≤ C * (T - t) ^ (α - 1) * q t) :
    ∀ t ∈ Ico 0 T,
      Real.exp (-(C / α) * T ^ α) * q 0 ≤ q t := by
  have h := lower_bound_of_relative_derivative hT hq hd
    (A := fun t => -(C / α) * (T - t) ^ α)
    (A' := fun t => C * (T - t) ^ (α - 1)) (B := 0)
    (fun t ht => (hasDerivAt_power_primitive hα ht.2).hasDerivWithinAt)
    (fun t ht => by linarith [neg_le_abs (q' t), hbound t ht])
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hC hα.le)) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
  simpa only [sub_zero] using h

/-- Differentiate `g/(4(T-t))` using the Ricci-flow diagonal equation. -/
lemma hasDerivWithinAt_normalized_pairing
    {q : ℝ → ℝ} {r T t : ℝ} {S : Set ℝ}
    (hq : HasDerivWithinAt q (-2 * r) S t) (ht : t < T) :
    HasDerivWithinAt (fun s => (4 * (T - s))⁻¹ * q s)
      ((q t - 2 * (T - t) * r) / (4 * (T - t) ^ 2)) S t := by
  have hd : HasDerivAt (fun s : ℝ => 4 * (T - s)) (-4) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul 4
  have hne : 4 * (T - t) ≠ 0 := ne_of_gt (by positivity)
  convert (hd.inv hne).hasDerivWithinAt.mul hq using 1
  dsimp
  field_simp
  ring

/-- Ricci roundness controls the derivative of the normalized diagonal pairing.
The factor `(T-t)⁻¹` exhibits why a mere vanishing relative error still needs a
quantitative decay estimate before time integration. -/
lemma abs_normalized_derivative_le
    {q r T t ε : ℝ} (ht : t < T)
    (hround : |2 * (T - t) * r - q| ≤ ε * q) :
    |(q - 2 * (T - t) * r) / (4 * (T - t) ^ 2)| ≤
      ε / (T - t) * ((4 * (T - t))⁻¹ * q) := by
  have hd : 0 < T - t := sub_pos.mpr ht
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (T - t) ^ 2), abs_sub_comm]
  calc
    |2 * (T - t) * r - q| / (4 * (T - t) ^ 2) ≤
        (ε * q) / (4 * (T - t) ^ 2) :=
      div_le_div_of_nonneg_right hround (by positivity)
    _ = ε / (T - t) * ((4 * (T - t))⁻¹ * q) := by field_simp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
