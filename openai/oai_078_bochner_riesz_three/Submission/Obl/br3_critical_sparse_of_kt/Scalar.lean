import Mathlib

-- From this LOT tree, o098, session x0392, b4949ba.
-- Scalar closure for x0355's minimal-content-cover route.
namespace Submission.Obl.br3_critical_sparse_of_kt

/-- Scalar cancellation at the critical complementary dimensions. -/
theorem cover_scalar_bound {ρ r s η κ ε A B p u l j I : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hA : 0 < A) (hB : 0 < B)
    (hp : 0 < p) (hu : 0 ≤ u) (hl : 0 ≤ l) (hj : 0 ≤ j)
    (hε : 0 ≤ ε) (hJ : j ≤ ρ ^ (-κ))
    (hcost : l * r ^ (1 + s) ≤ A * u * ρ ^ (1 + s))
    (hlower : ρ ^ η * p ≤ j * r ^ s * I)
    (hupper : I ≤ B * Real.sqrt ((ρ ^ (-η) * p * r ^ (2 - s)) * A) *
      r ^ (-ε) * Real.sqrt (p * l / r)) :
    (1 / (B ^ 2 * A ^ 2)) * ρ ^ (-(1 + s) + 3 * η + 2 * κ + 2 * ε) ≤ u := by
  have hr : 0 < r := hρ.trans_le hρr
  have hfull : ρ ^ η * p ≤ j * r ^ s *
      (B * Real.sqrt ((ρ ^ (-η) * p * r ^ (2 - s)) * A) *
        r ^ (-ε) * Real.sqrt (p * l / r)) :=
    hlower.trans (mul_le_mul_of_nonneg_left hupper (by positivity))
  have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ ρ ^ η * p)
    (by positivity : 0 ≤ j * r ^ s *
      (B * Real.sqrt ((ρ ^ (-η) * p * r ^ (2 - s)) * A) *
        r ^ (-ε) * Real.sqrt (p * l / r)))).mpr hfull
  have hηpow : (ρ ^ η) ^ (2 : ℕ) = ρ ^ (2 * η) := by
    rw [← Real.rpow_mul_natCast hρ.le]
    congr 1
    ring
  have hεpow : (r ^ (-ε)) ^ (2 : ℕ) = r ^ (-2 * ε) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  have hscale : (r ^ s) ^ (2 : ℕ) * r ^ (2 - s) / r = r ^ (1 + s) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr, ← Real.rpow_sub_one hr.ne']
    congr 1
    ring
  have hnorm : (j * r ^ s *
      (B * Real.sqrt ((ρ ^ (-η) * p * r ^ (2 - s)) * A) *
        r ^ (-ε) * Real.sqrt (p * l / r))) ^ (2 : ℕ) =
      (B ^ 2 * A * ρ ^ (-η) * j ^ 2 * (l * r ^ (1 + s)) * r ^ (-2 * ε)) * p ^ 2 := by
    calc
      _ = (B ^ 2 * A * ρ ^ (-η) * j ^ 2 * l *
          ((r ^ s) ^ (2 : ℕ) * r ^ (2 - s) / r) *
          (r ^ (-ε)) ^ (2 : ℕ)) * p ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (by positivity :
          0 ≤ (ρ ^ (-η) * p * r ^ (2 - s)) * A),
          Real.sq_sqrt (by positivity : 0 ≤ p * l / r)]
        ring
      _ = _ := by rw [hscale, hεpow]; ring
  rw [mul_pow, hηpow, hnorm] at hsquare
  have hcancel : ρ ^ (2 * η) ≤
      B ^ 2 * A * ρ ^ (-η) * j ^ 2 * (l * r ^ (1 + s)) * r ^ (-2 * ε) :=
    (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp hsquare
  have hJ2 : j ^ (2 : ℕ) ≤ ρ ^ (-2 * κ) := by
    have hh := (sq_le_sq₀ hj (Real.rpow_nonneg hρ.le (-κ))).mpr hJ
    rw [← Real.rpow_mul_natCast hρ.le] at hh
    convert hh using 1
    congr 1
    ring
  have hwidth : r ^ (-2 * ε) ≤ ρ ^ (-2 * ε) :=
    Real.rpow_le_rpow_of_nonpos hρ hρr (by linarith)
  have hfinal : ρ ^ (2 * η) ≤
      B ^ 2 * A ^ 2 * u * ρ ^ ((1 + s) - η - 2 * κ - 2 * ε) := by
    calc
      _ ≤ B ^ 2 * A * ρ ^ (-η) * j ^ 2 * (l * r ^ (1 + s)) * r ^ (-2 * ε) := hcancel
      _ ≤ B ^ 2 * A * ρ ^ (-η) * ρ ^ (-2 * κ) *
          (A * u * ρ ^ (1 + s)) * ρ ^ (-2 * ε) := by
        gcongr
      _ = (B ^ 2 * A ^ 2 * u) *
          (ρ ^ (-η) * ρ ^ (-2 * κ) * ρ ^ (1 + s) * ρ ^ (-2 * ε)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 2
        ring
  have hmult : 0 < B ^ 2 * A ^ 2 * ρ ^ ((1 + s) - η - 2 * κ - 2 * ε) := by
    positivity
  apply (mul_le_mul_iff_left₀ hmult).mp
  calc
    _ = ρ ^ (2 * η) := by
      have hpow : ρ ^ (-(1 + s) + 3 * η + 2 * κ + 2 * ε) *
          ρ ^ ((1 + s) - η - 2 * κ - 2 * ε) = ρ ^ (2 * η) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [show (1 / (B ^ 2 * A ^ 2) * ρ ^ (-(1 + s) + 3 * η + 2 * κ + 2 * ε)) *
          (B ^ 2 * A ^ 2 * ρ ^ ((1 + s) - η - 2 * κ - 2 * ε)) =
          ρ ^ (-(1 + s) + 3 * η + 2 * κ + 2 * ε) *
          ρ ^ ((1 + s) - η - 2 * κ - 2 * ε) by
        field_simp]
      exact hpow
    _ ≤ _ := by nlinarith only [hfinal]

end Submission.Obl.br3_critical_sparse_of_kt
