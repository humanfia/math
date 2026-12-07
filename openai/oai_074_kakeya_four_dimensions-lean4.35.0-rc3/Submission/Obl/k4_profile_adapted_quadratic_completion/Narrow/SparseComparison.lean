import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.T1DensityNumerics

/-! Scalar comparison of the actual coarse cap with the old fine density. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
noncomputable section
set_option autoImplicit false

theorem subpower_inverse_pow {N : ℝ} (hN : 0 < N) (lam : ℝ) (n : ℕ) :
    ((N ^ lam) ^ n)⁻¹ = N ^ (-(n : ℝ) * lam) := by
  rw [← Real.rpow_mul_natCast hN.le lam n,← Real.rpow_neg hN.le]
  congr 1
  ring

/-- The actual class-to-old ratio and OLD frame determinant lower bound
produce a fine density without dividing by a current selected prior. -/
theorem old_density_subpower_lower {N lam prep f δL q detOld mass oldMass : ℝ}
    (hN : 1 ≤ N) (ho : 0 < oldMass) (hq : 0 < q)
    (h484 : 484 ≤ N ^ lam) (hprep : prep ≤ lam)
    (hdet : q ^ 2 * N ^ (-2 * δL) ≤ detOld)
    (hratio : ((N ^ lam) ^ 13)⁻¹ * oldMass ≤ mass) :
    q ^ 2 * N ^ (-f - 2 * δL - 25 * lam) ≤
      oldCellDensity mass (((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prep) * detOld / 4) oldMass := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hdet0 : 0 < detOld := (mul_pos (sq_pos_of_pos hq) (Real.rpow_pos_of_pos hN0 _)).trans_le hdet
  have hlower := oldCellDensity_relative_lower ho (by positivity :
      0 ≤ ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prep) * detOld / 4) hratio
  have hband : N ^ (-f - lam) ≤ N ^ (-f - prep) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have heq : ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - lam) *
      (q ^ 2 * N ^ (-2 * δL)) / (N ^ lam) = q ^ 2 * N ^ (-f - 2 * δL - 25 * lam) := by
    rw [subpower_inverse_pow hN0 lam 13,subpower_inverse_pow hN0 lam 10,
      div_eq_mul_inv,← Real.rpow_neg hN0.le]
    calc _ = q ^ 2 * (N ^ (-(13 : ℝ) * lam) * N ^ (-(10 : ℝ) * lam) * N ^ (-f - lam) *
          N ^ (-2 * δL) * N ^ (-lam)) := by ring
         _ = _ := by
           rw [← Real.rpow_add hN0,← Real.rpow_add hN0,← Real.rpow_add hN0,← Real.rpow_add hN0]
           congr 2 <;> ring
  calc _ = ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - lam) *
          (q ^ 2 * N ^ (-2 * δL)) / (N ^ lam) := heq.symm
       _ ≤ ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prep) * detOld / 484 := by gcongr
       _ = ((N ^ lam) ^ 13)⁻¹ * (((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prep) * detOld / 4) / 121 := by ring
       _ ≤ _ := hlower

/-- Only the explicit sum of exponent costs matters in the T1 sparse
comparison. The fixed profile error stays among those costs. -/
theorem sparse_cell_density_comparison {N q f gain loss cost time θ C mesh density cap : ℝ}
    (hN : 1 < N) (hq : 0 < q) (hθ : 0 < θ) (hC : 0 < C) (hmesh : 0 < mesh)
    (hcap0 : 0 ≤ cap) (hcap : cap ≤ q ^ 2 * N ^ (-f - gain / 4))
    (hdensity : q ^ 2 * N ^ (-f - loss) ≤ density)
    (hcost : 512 * C * mesh ≤ N ^ cost) (htime : N ^ (-time) ≤ θ)
    (hbudget : loss + cost + time < gain / 4) :
    512 * cap / θ < density / (C * mesh) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hdensity0 : 0 < density :=
    (mul_pos (sq_pos_of_pos hq) (Real.rpow_pos_of_pos hN0 _)).trans_le hdensity
  apply (div_lt_div_iff₀ hθ (mul_pos hC hmesh)).mpr
  calc _ = cap * (512 * C * mesh) := by ring
       _ ≤ (q ^ 2 * N ^ (-f - gain / 4)) * N ^ cost :=
         mul_le_mul hcap hcost (by positivity) (by positivity)
       _ = q ^ 2 * N ^ (-f - gain / 4 + cost) := by rw [mul_assoc,← Real.rpow_add hN0]
       _ < q ^ 2 * N ^ (-f - loss - time) := by
         apply mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hq)
         exact Real.rpow_lt_rpow_of_exponent_lt hN (by linarith)
       _ = (q ^ 2 * N ^ (-f - loss)) * N ^ (-time) := by
         rw [mul_assoc,← Real.rpow_add hN0]
         congr 2 <;> ring
       _ ≤ density * θ := mul_le_mul hdensity htime (Real.rpow_nonneg hN0.le _) hdensity0.le
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
