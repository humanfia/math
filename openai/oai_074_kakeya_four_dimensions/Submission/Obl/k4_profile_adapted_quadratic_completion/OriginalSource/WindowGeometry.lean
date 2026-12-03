import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ReferenceGeometry

/-! Original isotropic determinant floors turn full-reference capacities into
actual counts at one original level. No selected class mass enters the floor. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
theorem original_isotropic_packet_volume_lower (hN : 1 ≤ N) (b : Fin p.C) :
    N ^ (-(2 * δ₀ * L)) * (((2 : ℝ) ^ p.T (p.lev b))⁻¹) ^ 3 ≤
      ((2 : ℝ) ^ p.T (p.lev b))⁻¹ * |(p.frame b).det| := by
  have hb := hp.level_bounds (p.lev b) (hp.label_level b)
  have hnw : |p.nw (p.lev b)| ≤ δ₀ * L := by simpa using hb.2.2.2.2.1
  have hpow : N ^ (-(2 * δ₀ * L)) ≤ N ^ (-(p.nw (p.lev b) + δ₀ * L)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [(abs_le.mp hnw).2])
  have hdet := hpow.trans (hp.narrowness b).1
  have hT : (0 : ℝ) < (2 : ℝ) ^ p.T (p.lev b) := by positivity
  have hfour : (4 : ℝ) ^ p.T (p.lev b) = ((2 : ℝ) ^ p.T (p.lev b)) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_two]
  calc
    _ ≤ (|(p.frame b).det| * (4 : ℝ) ^ p.T (p.lev b)) *
        (((2 : ℝ) ^ p.T (p.lev b))⁻¹) ^ 3 :=
      mul_le_mul_of_nonneg_right hdet (by positivity)
    _ = _ := by rw [hfour]; field_simp

include hp in
/-- A fixed original-level/world family pays one genuine isotropic volume
per member, against its FULL old trajectory-time reference. -/
theorem original_reference_card_lower (hN : 1 ≤ N) (j : ℕ) (w : Fin W)
    (Q : Finset (Fin p.C)) (hlevel : ∀ b ∈ Q, p.lev b = j)
    (hworld : ∀ b ∈ Q, p.world b = w) :
    (ENNReal.ofReal (ω w) * ENNReal.ofReal
      (N ^ (-f (p.r j) - 2 * δ₀ * L) * (((2 : ℝ) ^ p.T j)⁻¹) ^ 3)) *
        (Q.card : ENNReal) ≤
      ENNReal.ofReal p.κ * ∑ b ∈ Q, originalReference p ω ν b := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hentry (b : Fin p.C) : ENNReal.ofReal (ω (p.world b)) *
      ENNReal.ofReal (N ^ (-f (p.r (p.lev b)) - 2 * δ₀ * L) *
        (((2 : ℝ) ^ p.T (p.lev b))⁻¹) ^ 3) ≤
          ENNReal.ofReal p.κ * originalReference p ω ν b := by
    have hgeom := original_reference_geometric_budget hp hN0 b
    have he : N ^ (-f (p.r (p.lev b)) - 2 * δ₀ * L) =
        N ^ (-f (p.r (p.lev b))) * N ^ (-(2 * δ₀ * L)) := by
      rw [sub_eq_add_neg, Real.rpow_add hN0]
    rw [he, mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)]
    apply le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (original_isotropic_packet_volume_lower hp hN b))))
    simpa only [mul_assoc] using hgeom
  calc
    _ = ∑ _b ∈ Q, ENNReal.ofReal (ω w) * ENNReal.ofReal
        (N ^ (-f (p.r j) - 2 * δ₀ * L) * (((2 : ℝ) ^ p.T j)⁻¹) ^ 3) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ac_rfl
    _ ≤ ∑ b ∈ Q, ENNReal.ofReal p.κ * originalReference p ω ν b := by
      apply Finset.sum_le_sum
      intro b hb
      simpa only [hlevel b hb, hworld b hb] using hentry b
    _ = _ := (Finset.mul_sum ..).symm

end Original
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
