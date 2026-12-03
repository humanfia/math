import Submission.Obl.br3_high_low_box_duality.BoxEnergy

namespace Submission.Obl.br3_high_low_box_duality

open scoped BigOperators
open MeasureTheory
open Submission.Lib.BR3HighLow (incidenceCount)

theorem box_duality (χ : ℝ → ℝ) (hχ : Continuous χ) (hχnonneg : ∀ t, 0 ≤ χ t)
    (hχone : ∀ t, |t| ≤ 2 → χ t = 1) (hχzero : ∀ t, 3 ≤ |t| → χ t = 0)
    {ρ K : ℝ} (hρ : 0 < ρ) (hK : 4 ≤ K) (hKρ : K * ρ ≤ 1)
    (P L : Finset Plane) (hPb : ∀ p ∈ P, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    (hP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ dist p q)
    (hL : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1) :
    (max (incidenceCount ρ P L - (4 / K) * incidenceCount (K * ρ) P L) 0) ^ 2 ≤
      (4 / ρ ^ 2) * (P.card : ℝ) *
        (∫ z : ℝ × ℝ, χ z.1 * (∑ l ∈ L, tube (2 * ρ) (K * ρ - ρ / 2) l z) ^ 2) := by
  classical
  let f : ℝ × ℝ → ℝ := fun z => ∑ p ∈ P, pointBump (4 * ρ) p z
  let g₀ : ℝ × ℝ → ℝ := fun z => ∑ l ∈ L, tube (2 * ρ) (K * ρ - ρ / 2) l z
  let g : ℝ × ℝ → ℝ := fun z => Real.sqrt (χ z.1) * g₀ z
  let E : ℝ := ∫ z : ℝ × ℝ, χ z.1 * g₀ z ^ 2
  let D : ℝ := incidenceCount ρ P L - (4 / K) * incidenceCount (K * ρ) P L
  let m : ℝ := ρ ^ 2 / 4
  have hm : 0 < m := by dsimp [m]; positivity
  have hρ1 : ρ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K by linarith) hρ.le
    linarith
  obtain ⟨hR, haR, hc0, hc⟩ := box_profile_parameters hρ hK
  have hR1 : K * ρ - ρ / 2 ≤ 1 := by linarith
  have hfm : AEStronglyMeasurable f :=
    (integrable_finsetSum _ (fun p _ => pointBump_integrable (4 * ρ) p)).aestronglyMeasurable
  have hg₀m : Measurable g₀ := box_tube_sum_measurable _ _ L
  have hgm : AEStronglyMeasurable g :=
    ((hχ.measurable.comp measurable_fst).sqrt.mul hg₀m).aestronglyMeasurable
  have hfi : Integrable (fun z => f z ^ 2) := by
    have heq : (fun z => f z ^ 2) = fun z => ∑ p ∈ P, pointBump (4 * ρ) p z := by
      funext z
      exact wide_pointBumps_sq hρ P hP z
    rw [heq]
    exact integrable_finsetSum _ (fun p _ => pointBump_integrable (4 * ρ) p)
  have hgi : Integrable (fun z => g z ^ 2) := by
    have heq : (fun z => g z ^ 2) = fun z => χ z.1 * g₀ z ^ 2 := by
      funext z
      simp only [g, mul_pow, Real.sq_sqrt (hχnonneg z.1)]
    rw [heq]
    exact box_weighted_energy_integrable haR hR1 hχ hχzero L hL
  have hgsq : (∫ z, g z ^ 2) = E := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      simp only [g, mul_pow, Real.sq_sqrt (hχnonneg z.1)])
  have hfsq : (∫ z, f z ^ 2) = m * (P.card : ℝ) := wide_pointBumps_sq_integral hρ P hP
  have hfg : (fun z => f z * g z) = fun z => f z * g₀ z := by
    funext z
    dsimp [f]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hz : z ∈ pointSquare (4 * ρ) p
    · have hwindow := hχone z.1 (box_square_horizontal hρ.le hρ1 (hPb p hp).1 hz)
      simp [g, hwindow]
    · simp [pointBump, hz]
  have hpi (p l : Plane) :
      Integrable (fun z => pointBump (4 * ρ) p z * tube (2 * ρ) (K * ρ - ρ / 2) l z) := by
    apply (pointBump_integrable (4 * ρ) p).mul_bdd
      (box_tube_measurable _ _ _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => box_hp_abs_le _ _ _)
  have hsum : (∫ z, f z * g z) = ∑ p ∈ P, ∑ l ∈ L,
      ∫ z, pointBump (4 * ρ) p z * tube (2 * ρ) (K * ρ - ρ / 2) l z := by
    rw [hfg]
    simp only [f, g₀, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      exact integral_finsetSum _ (fun p hp => hpi p l)
    · intro l hl
      exact integrable_finsetSum _ (fun p hp => hpi p l)
  have hlower : m * D ≤ ∫ z, f z * g z := by
    rw [hsum]
    dsimp [m, D]
    rw [incidenceCount_eq_sum, incidenceCount_eq_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
    exact Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun l hl => by
      simpa only [mul_sub] using box_local_integral hρ hK (p := p) (hL l hl).1))
  have hupper : m * D ≤ Real.sqrt (m * (P.card : ℝ)) * Real.sqrt E := by
    have hh := integral_mul_le_sqrt_sq hfm hgm hfi hgi
    rw [hfsq, hgsq] at hh
    exact hlower.trans hh
  have hmax : m * max D 0 ≤ Real.sqrt (m * (P.card : ℝ)) * Real.sqrt E := by
    by_cases hD : 0 ≤ D
    · simpa only [max_eq_left hD] using hupper
    · rw [max_eq_right (le_of_not_ge hD), mul_zero]
      positivity
  have hsq := pow_le_pow_left₀ (mul_nonneg hm.le (le_max_right D 0)) hmax 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm.le (Nat.cast_nonneg _)),
    Real.sq_sqrt (show 0 ≤ E from by
      dsimp [E]
      exact integral_nonneg (fun z => mul_nonneg (hχnonneg z.1) (sq_nonneg _)))] at hsq
  apply le_of_mul_le_mul_left (a := m ^ 2) _ (sq_pos_of_pos hm)
  calc
    m ^ 2 * max D 0 ^ 2 ≤ m * (P.card : ℝ) * E := hsq
    _ = m ^ 2 * ((4 / ρ ^ 2) * (P.card : ℝ) * E) := by
      dsimp [m]
      field_simp
      <;> ring

end Submission.Obl.br3_high_low_box_duality
