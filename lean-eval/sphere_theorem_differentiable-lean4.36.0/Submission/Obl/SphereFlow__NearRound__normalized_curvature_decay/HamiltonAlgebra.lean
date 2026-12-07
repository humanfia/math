import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PowerAbsorption

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

/-- The mixed Laplacian term is absorbed by the good derivative term. -/
theorem hamilton_mixed_bound {S U G H K P b : ℝ}
    (hS : 0 ≤ S) (hU : 0 ≤ U) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hbianchi : G ≤ b * H) (hpinch : 16 * b * U ≤ (S + K) ^ 2)
    (hP : P ^ 2 ≤ 16 * G * U * H) :
    -(S + K) * H ≤ P := by
  have h1 : 16 * G * U * H ≤ 16 * b * U * H ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbianchi (show 0 ≤ 16 * U * H by positivity)]
  have h2 : 16 * b * U * H ^ 2 ≤ ((S + K) * H) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hpinch (sq_nonneg H)]
  have hpabs : |P| ≤ (S + K) * H :=
    (sq_le_sq₀ (abs_nonneg P) (by positivity)).mp (by simpa using hP.trans (h1.trans h2))
  nlinarith [(abs_le.mp hpabs).1]

/-- Dimension-independent algebra for Hamilton's cubic gradient barrier. -/
theorem hamilton_pointwise_evolution
    {S U G H N K C η dS dU dG lS lU lG P a b A d : ℝ}
    (hS : 0 ≤ S) (hU : 0 ≤ U) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hlarge : a + 6 * b ≤ A)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hNlow : d * S ^ 2 ≤ N) (hNup : N ≤ S ^ 2)
    (hbianchi : G ≤ b * H) (hpinch : 16 * b * U ≤ (S + K) ^ 2)
    (hP : P ^ 2 ≤ 16 * G * U * H)
    (heS : dS - lS = 2 * N)
    (heU : dU - lU ≤ C * S * U - 2 * H)
    (heG : dG - lG ≤ a * S * H) :
    (dG + A * ((S + K) * dU + U * dS) - η * (3 * S ^ 2 * dS)) -
      (lG + A * ((S + K) * lU + U * lS + P) -
        η * (3 * S ^ 2 * lS + 6 * S * G)) ≤
      A * (C + 2) * (S + K) * S * U - 6 * d * η * S ^ 4 := by
  have hPlo := hamilton_mixed_bound hS hU hH hK hbianchi hpinch hP
  have hPa := mul_le_mul_of_nonneg_left hPlo hA
  have hUa := mul_le_mul_of_nonneg_left heU (show 0 ≤ A * (S + K) by positivity)
  have hNa := mul_le_mul_of_nonneg_right hNup (show 0 ≤ 2 * A * U by positivity)
  have hNb := mul_le_mul_of_nonneg_right hNlow (show 0 ≤ 6 * η * S ^ 2 by positivity)
  have hGa := mul_le_mul_of_nonneg_left hbianchi (show 0 ≤ 6 * η * S by positivity)
  have hηa := mul_le_mul_of_nonneg_right hη1 (show 0 ≤ 6 * b * S * H by positivity)
  have hLa := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ S * H by positivity)
  have hKHa : 0 ≤ A * K * H := by positivity
  have hKSU : 0 ≤ A * K * S * U := by positivity
  have he := congrArg (fun z : ℝ => A * U * z - 3 * η * S ^ 2 * z) heS
  nlinarith

/-- A fixed shift absorbs the mixed term under a subquadratic tensor estimate. -/
theorem hamilton_shift_of_power {ι : Type*} (S U : ι → ℝ)
    {B p b : ℝ} (hp : 0 ≤ p) (hp2 : p < 2) (hb : 0 ≤ b)
    (hS : ∀ i, 0 ≤ S i) (hpinch : ∀ i, U i ≤ B * S i ^ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, 16 * b * U i ≤ (S i + K) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := subcritical_power_bounded
    (C := 16 * b * B) (a := 1) (q := 2) zero_lt_one hp hp2
  refine ⟨C + 1, by positivity, ?_⟩
  intro i
  have hi := hc (S i) (hS i)
  rw [Real.rpow_two, one_mul] at hi
  have hu := mul_le_mul_of_nonneg_left (hpinch i) (show 0 ≤ 16 * b by positivity)
  have hcross : 0 ≤ S i * (C + 1) := mul_nonneg (hS i) (by positivity)
  nlinarith [sq_nonneg C]

/-- Polynomial pinching gives a polynomial bound in the barrier's small parameter. -/
theorem hamilton_reaction_bound_of_power {ι : Type*} (S U : ι → ℝ)
    {L K B p a : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (ha : 0 < a)
    (hp : 0 ≤ p) (hp2 : p < 2)
    (hS : ∀ i, 1 ≤ S i) (hU : ∀ i, 0 ≤ U i)
    (hpinch : ∀ i, U i ≤ B * S i ^ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ i,
      L * (S i + K) * S i * U i - a * ε * S i ^ 4 ≤
        C * ε ^ (-(p + 2) / (2 - p)) := by
  obtain ⟨C, hC, hc⟩ := weighted_power_absorption
    (C := L * (1 + K) * B) (a := a) (p := p + 2) (q := 4) ha (by linarith) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro ε hε i
  have hs : 0 < S i := lt_of_lt_of_le zero_lt_one (hS i)
  have hfactor : S i + K ≤ (1 + K) * S i := by
    have := mul_le_mul_of_nonneg_left (hS i) hK
    nlinarith
  have hfirst := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfactor hL) (mul_nonneg hs.le (hU i))
  have hsecond := mul_le_mul_of_nonneg_left (hpinch i)
    (show 0 ≤ L * (1 + K) * S i ^ 2 by positivity)
  have heq : S i ^ 2 * S i ^ p = S i ^ (p + 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hs]
    congr 1
    ring
  have hprod : L * (S i + K) * S i * U i ≤ L * (1 + K) * B * S i ^ (p + 2) := by
    calc
      _ ≤ L * (1 + K) * S i ^ 2 * U i := by nlinarith [hfirst]
      _ ≤ L * (1 + K) * S i ^ 2 * (B * S i ^ p) := hsecond
      _ = _ := by rw [← heq]; ring
  have hh := hc ε (S i) hε hs
  have hpow : (4 : ℝ) - (p + 2) = 2 - p := by ring
  rw [hpow] at hh
  norm_num only [Real.rpow_ofNat] at hh
  exact (sub_le_sub_right hprod _).trans hh

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
