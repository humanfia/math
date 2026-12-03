import Submission.Obl.k4_profile_adapted_degree_reduction.CoarsePowerBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter

noncomputable section

/-- The BOX discovery volume paid by actual fine MK filling. -/
def discoveryVolumeFloor (N α g Cmk : ℝ) (q : ℕ) : ℝ :=
  nativeGroupFilling N α g q/((1000*Cmk)^2*(24*N^α)^3)

def discoveryVolumeCost (q : ℕ) : ℕ := 2*narrowPowerCost q+400

/-- The reciprocal discovery volume costs only a degree-dependent gain
power; ambient coefficient bounds affect mesh fineness only. -/
theorem discovery_volume_inverse_bound {N α g Cmk : ℝ} (q : ℕ)
    (hN : 1 ≤ N) (hα : 0 ≤ α) (hCmk : 0 < Cmk) :
    (discoveryVolumeFloor N α g Cmk q)⁻¹ ≤
      884736000000000*Cmk^2*N^(2*(narrowPowerCost q : ℝ)*g+306*α) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let X := N^α
  let Y := N^((narrowPowerCost q : ℝ)*g)
  have hX : 1 ≤ X := Real.one_le_rpow hN hα
  have hX0 : 0 < X := by dsimp [X]; positivity
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have heff : N^(-100*α) = (X^100)⁻¹ := by
    rw [show -100*α = -(α*(100 : ℕ)) by norm_num; ring,Real.rpow_neg hN0.le,
      Real.rpow_mul_natCast hN0.le]
  have hstrip : N^(-(narrowPowerCost q : ℝ)*g) = Y⁻¹ := by
    rw [show -(narrowPowerCost q : ℝ)*g = -((narrowPowerCost q : ℝ)*g) by ring,Real.rpow_neg hN0.le]
  have hid : (discoveryVolumeFloor N α g Cmk q)⁻¹ =
      512*(1000*Cmk)^2*(1+4*X)^3*(24*X)^3*Y^2*X^300 := by
    unfold discoveryVolumeFloor nativeGroupFilling
    rw [heff,hstrip]
    change ((((Y⁻¹)^2/(1+4*X)^3/8)*((X^100)⁻¹/4)^3)/((1000*Cmk)^2*(24*X)^3))⁻¹ = _
    field_simp
    <;> ring
  have hA : 1+4*X ≤ 5*X := by linarith
  have hp : Y^2*X^306 = N^(2*(narrowPowerCost q : ℝ)*g+306*α) := by
    dsimp [X,Y]
    rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_mul_natCast hN0.le,← Real.rpow_add hN0]
    congr 1
    norm_num
    ring
  calc
    _ = 512*(1000*Cmk)^2*(1+4*X)^3*(24*X)^3*Y^2*X^300 := hid
    _ ≤ 512*(1000*Cmk)^2*(5*X)^3*(24*X)^3*Y^2*X^300 := by gcongr
    _ = 884736000000000*Cmk^2*(Y^2*X^306) := by ring
    _ = _ := by rw [hp]

/-- A uniform eventual cutoff pays the actual volume-carrier cap by a
fixed gain-sized power, before every later path, atlas, source or mesh. -/
theorem eventually_discovery_volume_cap (q : ℕ) (Cmk : ℝ) (hCmk : 0 < Cmk)
    {α g : ℝ} (hα : 0 ≤ α) (hg : 0 < g) (hαg : α ≤ g) :
    ∀ᶠ N : ℝ in atTop,
      0 < discoveryVolumeFloor N α g Cmk q ∧
      (discoveryVolumeFloor N α g Cmk q)⁻¹ ≤ N^((discoveryVolumeCost q : ℝ)*g) := by
  have hconst : ∀ᶠ N : ℝ in atTop, 884736000000000*Cmk^2 ≤ N^g :=
    (tendsto_rpow_atTop hg).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℝ),hconst] with N hN hconstant
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  refine ⟨by unfold discoveryVolumeFloor nativeGroupFilling; positivity,?_⟩
  calc
    _ ≤ 884736000000000*Cmk^2*N^(2*(narrowPowerCost q : ℝ)*g+306*α) :=
      discovery_volume_inverse_bound q hN hα hCmk
    _ ≤ N^g*N^(2*(narrowPowerCost q : ℝ)*g+306*α) :=
      mul_le_mul_of_nonneg_right hconstant (by positivity)
    _ = N^(g+2*(narrowPowerCost q : ℝ)*g+306*α) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hN
      simp only [discoveryVolumeCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      nlinarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
