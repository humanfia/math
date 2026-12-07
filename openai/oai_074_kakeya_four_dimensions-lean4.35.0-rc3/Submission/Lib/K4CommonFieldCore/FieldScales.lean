/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/FieldScales.lean. -/
import Mathlib

namespace Submission.Lib.K4CommonFieldCore

/-- Numerical parameters of the local common-field construction. -/
structure FieldScales where
  H : ℝ
  δ : ℝ
  e : ℝ
  χb : ℝ
  χv : ℝ
  γ : ℝ
  ω : ℝ
  ζ : ℝ
  B : ℝ
  K : ℝ
  Kβ : ℝ
  r : ℝ
  bdir : ℝ
  bfar : ℝ
  m : ℝ
  E : ℝ

namespace FieldScales

noncomputable def density (p : FieldScales) : ℝ := p.H⁻¹^2-p.bdir
def area (p : FieldScales) : ℝ := 144*p.H*(2*p.H)^2
def rowError (p : FieldScales) : ℝ := (1+4*p.H)*p.e
noncomputable def snapError (p : FieldScales) : ℝ := 3*p.rowError+16*p.rowError*p.K/p.ζ
noncomputable def gridMass (p : FieldScales) : ℝ :=
  (p.density/(37*p.H)^2)^3/(2*p.area^2*(7*p.B)^4)
noncomputable def transportError (p : FieldScales) : ℝ :=
  p.e+p.snapError+2*p.Kβ*(1+2*p.B)*(p.δ*(1+2*p.H)/p.γ+p.ω)
noncomputable def mixedBound (p : FieldScales) : ℝ :=
  8*((24/((p.m/2)/(p.H*p.H)))^2*(p.E+p.H*p.e))/(p.r/(2*p.Kβ))^2
noncomputable def coefficientBound (p : FieldScales) : ℝ := p.Kβ+4*p.Kβ^3/p.γ
noncomputable def finalError (p : FieldScales) : ℝ := p.E+p.mixedBound*(2*p.B)^2

/-- All scale inequalities are independent of the source laws and fields. -/
structure Valid (p : FieldScales) : Prop where
  H_lower : 1 ≤ p.H
  delta_pos : 0 < p.δ
  delta_le_one : p.δ ≤ 1
  error_pos : 0 < p.e
  chart_b_pos : 0 < p.χb
  chart_v_pos : 0 < p.χv
  direction_gap_pos : 0 < p.γ
  grid_mesh_pos : 0 < p.ω
  anchor_gap_pos : 0 < p.ζ
  box_pos : 0 < p.B
  interpolation_bound_lower : 1 ≤ p.K
  beta_bound_lower : 1 ≤ p.Kβ
  far_radius_pos : 0 < p.r
  near_direction_nonneg : 0 ≤ p.bdir
  near_direction_small : p.bdir < p.H⁻¹^2
  near_axis_nonneg : 0 ≤ p.bfar
  half_budget : 4*p.H*p.bfar ≤ 1
  fine_mesh : p.δ ≤ p.ω
  grid_error : p.ω ≤ p.e
  grid_box : p.ω ≤ p.B
  chart_mesh : 4*(2*p.H)*p.ω ≤ p.χb
  velocity_mesh : p.δ ≤ p.χv
  box_budget : 2*p.H*(1+2*p.H)/p.γ ≤ p.B
  coefficient_budget : p.H*(1+p.B+p.ω) ≤ p.K
  interpolation_budget :
    2*p.area^2*(7*p.B)^3*4*(p.ζ+p.ω) ≤ (p.density/(37*p.H)^2)^3
  mass_pos : 0 < p.m
  mass_floor : p.m ≤ p.gridMass
  beta_budget : 2*p.K^2/p.ζ ≤ p.Kβ
  constant_budget : p.K ≤ p.Kβ
  axes_budget : 2*p.H ≤ p.Kβ
  actual_error_nonneg : 0 ≤ p.E
  actual_error_budget : p.transportError ≤ p.E
  second_error_budget : p.e+7*p.rowError ≤ p.E

end FieldScales
end Submission.Lib.K4CommonFieldCore
