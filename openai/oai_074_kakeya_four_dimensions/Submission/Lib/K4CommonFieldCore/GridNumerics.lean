/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/GridNumerics.lean. -/
import Mathlib

namespace Submission.Lib.K4CommonFieldCore

/-- The mesh width cancels out of the weighted-grid interpolation floor.
Only a sufficiently small near-row radius and mesh are needed. -/
theorem grid_interpolation_mass_floor {a W M D D₀ ω ζ I J G : ℝ}
    (ha : 0 < a) (haW : a ≤ W) (hW : W ≤ 1)
    (hM : 0 < M) (hD : 0 < D) (hD₀ : 0 ≤ D₀)
    (hω : 0 < ω) (hζ : 0 ≤ ζ) (hI : 0 < I) (hJ : 0 < J) (hG : 0 ≤ G)
    (hIc : I*ω ≤ D) (hJc : J*ω ≤ D) (hGc : G*ω ≤ D₀*(ζ+ω))
    (hbudget : 2*M^2*D^3*D₀*(ζ+ω) ≤ a^3) :
    0 < W^3/((M*ω^2)^2*I^2)-G*J*W ∧
      a^3/(2*M^2*D^4) ≤ (W^3/((M*ω^2)^2*I^2)-G*J*W)/J^2 := by
  have hW0 : 0 < W := ha.trans_le haW
  have hω2 : 0 < ω^2 := sq_pos_of_pos hω
  have hI2 : (I*ω)^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) hIc 2
  have hJ2 : (J*ω)^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) hJc 2
  have hden : (M*ω^2)^2*I^2 ≤ M^2*D^2*ω^2 := by
    calc _ = M^2*(I*ω)^2*ω^2 := by ring
      _ ≤ M^2*D^2*ω^2 := by gcongr
  have hfirst : a^3/(M^2*D^2*ω^2) ≤ W^3/((M*ω^2)^2*I^2) := by
    calc _ ≤ a^3/((M*ω^2)^2*I^2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le haW 3) (by positivity)
  have hbad : G*J*W ≤ (D₀*D*(ζ+ω))/ω^2 := by
    calc G*J*W ≤ G*J := by nlinarith [mul_nonneg hG hJ.le]
      _ = (G*ω)*(J*ω)/ω^2 := by field_simp
      _ ≤ (D₀*(ζ+ω)*D)/ω^2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul hGc hJc (by positivity) (by positivity)) hω2.le
      _ = _ := by ring
  have hbudget' : D₀*D*(ζ+ω) ≤ a^3/(2*M^2*D^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*M^2*D^2)).2
    convert hbudget using 1
    ring
  have hbad' : G*J*W ≤ a^3/(2*M^2*D^2*ω^2) := by
    calc G*J*W ≤ (D₀*D*(ζ+ω))/ω^2 := hbad
      _ ≤ (a^3/(2*M^2*D^2))/ω^2 := div_le_div_of_nonneg_right hbudget' hω2.le
      _ = _ := by rw [div_div]
  have hhalf : a^3/(2*M^2*D^2*ω^2) ≤ W^3/((M*ω^2)^2*I^2)-G*J*W := by
    have heq : a^3/(M^2*D^2*ω^2) = 2*(a^3/(2*M^2*D^2*ω^2)) := by ring
    rw [heq] at hfirst
    linarith
  refine ⟨(by positivity : 0 < a^3/(2*M^2*D^2*ω^2)).trans_le hhalf,?_⟩
  calc a^3/(2*M^2*D^4) ≤ a^3/(2*M^2*D^2*(J*ω)^2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        calc 2*M^2*D^2*(J*ω)^2 ≤ 2*M^2*D^2*D^2 := by gcongr
          _ = _ := by ring
    _ = (a^3/(2*M^2*D^2*ω^2))/J^2 := by rw [div_div]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hhalf (sq_nonneg J)

end Submission.Lib.K4CommonFieldCore
