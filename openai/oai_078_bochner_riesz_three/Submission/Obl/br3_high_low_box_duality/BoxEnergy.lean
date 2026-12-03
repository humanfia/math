import Submission.Obl.br3_high_low_box_duality.BoxProfiles

namespace Submission.Obl.br3_high_low_box_duality

open scoped BigOperators
open MeasureTheory
open Submission.Lib.BR3HighLow (incidenceCount)

theorem box_tube_sum_bound (a R : ℝ) (L : Finset Plane) (z : ℝ × ℝ) :
    |∑ l ∈ L, tube a R l z| ≤ (L.card : ℝ) * (1 + |a / R|) := by
  calc
    _ ≤ ∑ l ∈ L, |tube a R l z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ L, (1 + |a / R|) := by
      exact Finset.sum_le_sum (fun l _ => box_hp_abs_le a R _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem box_tube_sum_measurable (a R : ℝ) (L : Finset Plane) :
    Measurable (fun z => ∑ l ∈ L, tube a R l z) :=
  Finset.measurable_sum L (fun l _ => box_tube_measurable a R l)

theorem box_tube_zero_of_large_vertical {a R : ℝ} (haR : a ≤ R) (hR : R ≤ 1)
    {l : Plane} (hl : |l 0| ≤ 1 ∧ |l 1| ≤ 1) {z : ℝ × ℝ}
    (hx : |z.1| ≤ 3) (hy : 5 < |z.2|) : tube a R l z = 0 := by
  apply box_tube_zero haR
  by_contra hn
  have ht : |z.2 - l 0 * z.1 - l 1| ≤ R := le_of_not_gt hn
  have hh : |z.2| ≤ |z.2 - l 0 * z.1 - l 1| + |l 0 * z.1| + |l 1| := by
    have h := abs_add_le ((z.2 - l 0 * z.1 - l 1) + l 0 * z.1) (l 1)
    have h' := abs_add_le (z.2 - l 0 * z.1 - l 1) (l 0 * z.1)
    have heq : ((z.2 - l 0 * z.1 - l 1) + l 0 * z.1) + l 1 = z.2 := by ring
    rw [heq] at h
    linarith
  have hmul : |l 0 * z.1| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hl.1 hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  linarith [hl.2]

/-- All energy integrals used in the box argument are genuine integrals. -/
theorem box_weighted_energy_integrable {a R : ℝ} (haR : a ≤ R) (hR : R ≤ 1)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχzero : ∀ x, 3 ≤ |x| → χ x = 0)
    (L : Finset Plane) (hL : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1) :
    Integrable (fun z : ℝ × ℝ => χ z.1 * (∑ l ∈ L, tube a R l z) ^ 2) := by
  let Q : Set (ℝ × ℝ) := Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-5 : ℝ) 5
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hiχ : IntegrableOn (fun z : ℝ × ℝ => χ z.1) Q :=
    ContinuousOn.integrableOn_compact hQ (hχ.comp continuous_fst).continuousOn
  have hm : Measurable (fun z : ℝ × ℝ => (∑ l ∈ L, tube a R l z) ^ 2) :=
    (box_tube_sum_measurable a R L).pow_const _
  have hi : IntegrableOn (fun z : ℝ × ℝ => χ z.1 * (∑ l ∈ L, tube a R l z) ^ 2) Q := by
    apply hiχ.mul_bdd (c := ((L.card : ℝ) * (1 + |a / R|)) ^ 2) hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    have hh := pow_le_pow_left₀ (abs_nonneg _) (box_tube_sum_bound a R L z) 2
    simpa only [Real.norm_eq_abs, abs_pow] using hh
  apply hi.integrable_of_forall_notMem_eq_zero
  intro z hz
  by_cases hx : |z.1| ≤ 3
  · have hy : 5 < |z.2| := by
      by_contra hn
      have hy : |z.2| ≤ 5 := le_of_not_gt hn
      exact hz ⟨abs_le.mp hx, abs_le.mp hy⟩
    have hzero : ∑ l ∈ L, tube a R l z = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      exact box_tube_zero_of_large_vertical haR hR (hL l hl) hx hy
    simp [hzero]
  · simp [hχzero z.1 (le_of_lt (lt_of_not_ge hx))]

theorem box_local_integral {ρ K : ℝ} (hρ : 0 < ρ) (hK : 4 ≤ K)
    {p l : Plane} (hl : |l 0| ≤ 1) :
    (ρ ^ 2 / 4) * (incidenceIndicator ρ p l - (4 / K) * incidenceIndicator (K * ρ) p l) ≤
      ∫ z, pointBump (4 * ρ) p z * tube (2 * ρ) (K * ρ - ρ / 2) l z := by
  let c := incidenceIndicator ρ p l - (4 / K) * incidenceIndicator (K * ρ) p l
  have hpi : Integrable (fun z => pointBump (4 * ρ) p z * tube (2 * ρ) (K * ρ - ρ / 2) l z) := by
    apply (pointBump_integrable (4 * ρ) p).mul_bdd
      (box_tube_measurable _ _ _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => box_hp_abs_le _ _ _)
  have hh : (∫ z, pointBump (4 * ρ) p z * c) ≤
      ∫ z, pointBump (4 * ρ) p z * tube (2 * ρ) (K * ρ - ρ / 2) l z := by
    apply integral_mono ((pointBump_integrable (4 * ρ) p).mul_const c) hpi
    intro z
    by_cases hz : z ∈ pointSquare (4 * ρ) p
    · simpa only [pointBump, Set.indicator_of_mem hz, one_mul] using box_profile_local hρ hK hl hz
    · simp [pointBump, hz]
  rw [integral_mul_const, pointBump_integral (by positivity : 0 ≤ 4 * ρ)] at hh
  convert hh using 1 <;> dsimp [c] <;> ring

end Submission.Obl.br3_high_low_box_duality
