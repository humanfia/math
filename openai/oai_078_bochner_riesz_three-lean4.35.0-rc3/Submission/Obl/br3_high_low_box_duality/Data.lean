import Submission.Lib.BR3Incidence
import Submission.Lib.BR3HighLow

/-!
# Point squares and Cauchy–Schwarz for the high-low estimate

Adapted from this tree, o034, x0121 commits ae836a8 and d879eff.
The strip-profile definitions were written by x0124 in commit 7fa44c1.
-/

namespace Submission.Obl.br3_high_low_box_duality

open scoped BigOperators
open MeasureTheory
open Submission.Lib.BR3HighLow (incidenceCount)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def hp (a R t : ℝ) : ℝ :=
  (Set.Icc (-a) a).indicator (fun _ => (1 : ℝ)) t -
    a / R * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) t

/-- The high part of the strip of the line `y.2 = l 0 * y.1 + l 1`. -/
noncomputable def tube (a R : ℝ) (l : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ) : ℝ :=
  hp a R (y.2 - l 0 * y.1 - l 1)

def pointSquare (ρ : ℝ) (p : Plane) : Set (ℝ × ℝ) :=
  Set.Icc (p 0 - ρ / 16) (p 0 + ρ / 16) ×ˢ
    Set.Icc (p 1 - ρ / 16) (p 1 + ρ / 16)

theorem pointSquare_measurable (ρ : ℝ) (p : Plane) : MeasurableSet (pointSquare ρ p) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem pointSquare_compact (ρ : ℝ) (p : Plane) : IsCompact (pointSquare ρ p) :=
  isCompact_Icc.prod isCompact_Icc

theorem pointSquare_real_volume {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Plane) :
    volume.real (pointSquare ρ p) = ρ ^ 2 / 64 := by
  change (volume.prod (volume : Measure ℝ)).real
    (Set.Icc (p 0 - ρ / 16) (p 0 + ρ / 16) ×ˢ
      Set.Icc (p 1 - ρ / 16) (p 1 + ρ / 16)) = _
  rw [measureReal_prod_prod]
  simp only [measureReal_def]
  simp only [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ p 0 + ρ / 16 - (p 0 - ρ / 16)),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ p 1 + ρ / 16 - (p 1 - ρ / 16))]
  ring

theorem pointSquare_disjoint_of_quarter_sep {ρ : ℝ} (hρ : 0 < ρ) {p q : Plane}
    (hsep : ρ / 4 ≤ dist p q) : Disjoint (pointSquare ρ p) (pointSquare ρ q) := by
  apply Set.disjoint_left.mpr
  intro z hp hq
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  have h0 : |p 0 - q 0| ≤ ρ / 8 := by
    apply abs_le.mpr
    constructor <;> linarith [hp0.1, hp0.2, hq0.1, hq0.2]
  have h1 : |p 1 - q 1| ≤ ρ / 8 := by
    apply abs_le.mpr
    constructor <;> linarith [hp1.1, hp1.2, hq1.1, hq1.2]
  have h0s : (p 0 - q 0) ^ 2 ≤ (ρ / 8) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1s : (p 1 - q 1) ^ 2 ≤ (ρ / 8) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hd := Submission.Lib.BR3Incidence.plane_dist_sq p q
  nlinarith [sq_nonneg (dist p q - ρ / 4)]

noncomputable def pointBump (ρ : ℝ) (p : Plane) : ℝ × ℝ → ℝ :=
  (pointSquare ρ p).indicator (fun _ => 1)

theorem pointBump_integrable (ρ : ℝ) (p : Plane) : Integrable (pointBump ρ p) := by
  have hi : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (pointSquare ρ p) :=
    integrableOn_const (pointSquare_compact ρ p).measure_ne_top
  exact (integrable_indicator_iff (pointSquare_measurable ρ p)).mpr hi

theorem pointBump_integral {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Plane) :
    (∫ z, pointBump ρ p z) = ρ ^ 2 / 64 := by
  calc
    _ = volume.real (pointSquare ρ p) := by
      simpa only [pointBump, smul_eq_mul, mul_one] using
        (integral_indicator_const (μ := (volume : Measure (ℝ × ℝ))) (1 : ℝ)
          (pointSquare_measurable ρ p))
    _ = _ := pointSquare_real_volume hρ p

theorem pointBump_sq (ρ : ℝ) (p : Plane) (z : ℝ × ℝ) :
    pointBump ρ p z ^ 2 = pointBump ρ p z := by
  classical
  by_cases hz : z ∈ pointSquare ρ p <;> simp [pointBump, hz]

/-- Squares of half-side `ρ/4` are still disjoint at point separation `ρ`. -/
theorem wide_pointBumps_sq {ρ : ℝ} (hρ : 0 < ρ) (P : Finset Plane)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ dist p q) (z : ℝ × ℝ) :
    (∑ p ∈ P, pointBump (4 * ρ) p z) ^ 2 = ∑ p ∈ P, pointBump (4 * ρ) p z := by
  classical
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  calc
    ∑ q ∈ P, pointBump (4 * ρ) p z * pointBump (4 * ρ) q z =
        pointBump (4 * ρ) p z * pointBump (4 * ρ) p z := by
      apply Finset.sum_eq_single p
      · intro q hq hqp
        have hd := pointSquare_disjoint_of_quarter_sep (by positivity : 0 < 4 * ρ)
          (p := p) (q := q) (by simpa using hsep p hp q hq (Ne.symm hqp))
        by_cases hpz : z ∈ pointSquare (4 * ρ) p
        · have hqz : z ∉ pointSquare (4 * ρ) q := fun hqz => Set.disjoint_left.mp hd hpz hqz
          simp [pointBump, hqz]
        · simp [pointBump, hpz]
      · simp [hp]
    _ = _ := by simpa only [pow_two] using pointBump_sq (4 * ρ) p z

theorem wide_pointBumps_sq_integral {ρ : ℝ} (hρ : 0 < ρ) (P : Finset Plane)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ dist p q) :
    (∫ z, (∑ p ∈ P, pointBump (4 * ρ) p z) ^ 2) = ρ ^ 2 / 4 * (P.card : ℝ) := by
  simp_rw [wide_pointBumps_sq hρ P hsep]
  rw [integral_finsetSum _ (fun p _ => pointBump_integrable (4 * ρ) p)]
  simp_rw [pointBump_integral (by positivity : 0 ≤ 4 * ρ)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Cauchy–Schwarz for real functions, stated using ordinary square integrals. -/
theorem integral_mul_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun z => f z ^ 2) μ) (hg2 : Integrable (fun z => g z ^ 2) μ) :
    (∫ z, f z * g z ∂μ) ≤
      Real.sqrt (∫ z, f z ^ 2 ∂μ) * Real.sqrt (∫ z, g z ^ 2 ∂μ) := by
  have hflp := (memLp_two_iff_integrable_sq hf).mpr hf2
  have hglp := (memLp_two_iff_integrable_sq hg).mpr hg2
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hflp) (by simpa using hglp)
  calc
    _ ≤ ‖∫ z, f z * g z ∂μ‖ := le_abs_self _
    _ ≤ ∫ z, ‖f z * g z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, ‖f z‖ * ‖g z‖ ∂μ := by simp only [norm_mul]
    _ ≤ (∫ z, ‖f z‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ z, ‖g z‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hh
    _ = _ := by simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow]

noncomputable def incidenceIndicator (r : ℝ) (p l : Plane) : ℝ :=
  if |p 1 - l 0 * p 0 - l 1| ≤ r then 1 else 0

theorem incidenceCount_eq_sum (r : ℝ) (P L : Finset Plane) :
    incidenceCount r P L = ∑ p ∈ P, ∑ l ∈ L, incidenceIndicator r p l := by
  classical
  simp only [Submission.Lib.BR3HighLow.incidenceCount, incidenceIndicator, Finset.sum_boole]

end Submission.Obl.br3_high_low_box_duality
