import Submission.Obl.k4_profile_adapted_degree_reduction.HeavyCoarseGroups

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter

noncomputable section

/-- A fixed power, depending only on the potential degree, pays the
actual MK and query-share census. -/
def coarseGroupMassPower (q : ℕ) : ℕ := 2*narrowPowerCost q+2000

theorem coarse_census_cost_power {N α g Cmk : ℝ} (q : ℕ) (hN : 1 ≤ N) (hα : 0 ≤ α) :
    coarseCensusCost N α g q Cmk (N^(-1000*α)) ≤
      2176000000000*Cmk^2*N^(2*(narrowPowerCost q : ℝ)*g+1304*α) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let X := N^α
  let Y := N^((narrowPowerCost q : ℝ)*g)
  have hX : 1 ≤ X := Real.one_le_rpow hN hα
  have hX0 : 0 < X := by dsimp [X]; positivity
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hshare : N^(-1000*α) = (X^1000)⁻¹ := by
    rw [show -1000*α = -(α*(1000 : ℕ)) by norm_num; ring,Real.rpow_neg hN0.le,
      Real.rpow_mul_natCast hN0.le]
  have heff : N^(-100*α) = (X^100)⁻¹ := by
    rw [show -100*α = -(α*(100 : ℕ)) by norm_num; ring,Real.rpow_neg hN0.le,
      Real.rpow_mul_natCast hN0.le]
  have hstrip : N^(-(narrowPowerCost q : ℝ)*g) = Y⁻¹ := by
    rw [show -(narrowPowerCost q : ℝ)*g = -((narrowPowerCost q : ℝ)*g) by ring,Real.rpow_neg hN0.le]
  have hid : coarseCensusCost N α g q Cmk (N^(-1000*α)) =
      1024*(1000*Cmk)^2*(12*X+5)*(1+4*X)^3*(Y^2*X^1300) := by
    unfold coarseCensusCost nativeGroupFilling
    rw [hshare,heff,hstrip]
    change 2*(1000*Cmk)^2*(12*X+5)/((X^1000)⁻¹*
      (((Y⁻¹)^2/(1+4*X)^3/8)*((X^100)⁻¹/4)^3)) = _
    field_simp
    <;> ring
  have hD : 12*X+5 ≤ 17*X := by linarith
  have hA : 1+4*X ≤ 5*X := by linarith
  have hp : Y^2*X^1304 = N^(2*(narrowPowerCost q : ℝ)*g+1304*α) := by
    dsimp [X,Y]
    rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_mul_natCast hN0.le,← Real.rpow_add hN0]
    congr 1
    norm_num
    ring
  calc
    _ = 1024*(1000*Cmk)^2*(12*X+5)*(1+4*X)^3*(Y^2*X^1300) := hid
    _ ≤ 1024*(1000*Cmk)^2*(17*X)*(5*X)^3*(Y^2*X^1300) := by gcongr
    _ = 2176000000000*Cmk^2*(Y^2*X^1304) := by ring
    _ = _ := by rw [hp]

/-- The real census's smallness condition is automatic at this fixed
small-step power, uniformly over all later original path and atlas data. -/
theorem eventually_coarse_census_small (q : ℕ) (Cmk : ℝ) {α g : ℝ}
    (hα : 0 ≤ α) (hg : 0 < g) (hαg : α ≤ g) :
    ∀ᶠ N : ℝ in atTop,
      coarseCensusCost N α g q Cmk (N^(-1000*α))*
        N^(-(coarseGroupMassPower q : ℝ)*g)*(⌈N^α⌉₊ : ℝ) < N^(-5*α) := by
  have hconst : ∀ᶠ N : ℝ in atTop, 4352000000000*Cmk^2 < N^g :=
    (tendsto_rpow_atTop hg).eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℝ),hconst] with N hN hconstant
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hceil : (⌈N^α⌉₊ : ℝ) ≤ 2*N^α := by
    have hh := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le α)).le
    have hp : 1 ≤ N^α := Real.one_le_rpow hN hα
    linarith
  have hc := coarse_census_cost_power q hN hα (g := g) (Cmk := Cmk)
  calc
    _ ≤ (2176000000000*Cmk^2*N^(2*(narrowPowerCost q : ℝ)*g+1304*α))*
        N^(-(coarseGroupMassPower q : ℝ)*g)*(2*N^α) := by
      gcongr
    _ = (4352000000000*Cmk^2)*N^((2*(narrowPowerCost q : ℝ)-(coarseGroupMassPower q : ℝ))*g+1305*α) := by
      rw [Real.rpow_add hN0,Real.rpow_add hN0]
      rw [show (2*(narrowPowerCost q : ℝ)-(coarseGroupMassPower q : ℝ))*g =
        2*(narrowPowerCost q : ℝ)*g+(-(coarseGroupMassPower q : ℝ)*g) by ring,
        Real.rpow_add hN0]
      have hp : N^(1304*α)*N^α = N^(1305*α) := by rw [← Real.rpow_add hN0]; congr 1; ring
      rw [← hp]
      ring
    _ < N^g*N^((2*(narrowPowerCost q : ℝ)-(coarseGroupMassPower q : ℝ))*g+1305*α) :=
      mul_lt_mul_of_pos_right hconstant (by positivity)
    _ = N^(g+(2*(narrowPowerCost q : ℝ)-(coarseGroupMassPower q : ℝ))*g+1305*α) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hN
      simp only [coarseGroupMassPower,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      nlinarith

/-- The upper/lower original query densities cancel their shared profile
value. The resulting normalized cap costs only the chosen small step. -/
theorem eventually_coarse_normalized_cap_power (q : ℕ) {α ζ g : ℝ}
    (hα : 0 ≤ α) (hg : 0 < g) (hαg : α ≤ g) (hζg : ζ ≤ g) :
    ∀ᶠ N : ℝ in atTop, ∀ fQuery : ℝ,
      N^(-fQuery+ζ)*16*(1+(N^α+3)^2)/
        (N^(-(coarseGroupMassPower q : ℝ)*g)*N^(-fQuery-ζ)) ≤
          N^(((coarseGroupMassPower q : ℝ)+5)*g) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hg).eventually_ge_atTop (272 : ℝ)] with N hN hconst
  intro fQuery
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hX : 1 ≤ N^α := Real.one_le_rpow hN hα
  have hquad : 16*(1+(N^α+3)^2) ≤ 272*(N^α)^2 := by nlinarith [sq_nonneg (N^α-1)]
  have hid : N^(-fQuery+ζ)*16*(1+(N^α+3)^2)/
      (N^(-(coarseGroupMassPower q : ℝ)*g)*N^(-fQuery-ζ)) =
      (16*(1+(N^α+3)^2))*N^((coarseGroupMassPower q : ℝ)*g+2*ζ) := by
    calc
      _ = (16*(1+(N^α+3)^2))*(N^(-fQuery+ζ)/
        (N^(-(coarseGroupMassPower q : ℝ)*g)*N^(-fQuery-ζ))) := by ring
      _ = _ := by rw [← Real.rpow_add hN0,← Real.rpow_sub hN0]; congr 2; ring
  calc
    _ = (16*(1+(N^α+3)^2))*N^((coarseGroupMassPower q : ℝ)*g+2*ζ) := hid
    _ ≤ (272*(N^α)^2)*N^((coarseGroupMassPower q : ℝ)*g+2*ζ) := by gcongr
    _ = 272*N^(2*α+(coarseGroupMassPower q : ℝ)*g+2*ζ) := by
      rw [← Real.rpow_mul_natCast hN0.le,mul_assoc,← Real.rpow_add hN0]
      congr 2
      norm_num
      ring
    _ ≤ N^g*N^(2*α+(coarseGroupMassPower q : ℝ)*g+2*ζ) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = N^(g+2*α+(coarseGroupMassPower q : ℝ)*g+2*ζ) := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)

/-- Enlarging the numeric cap keeps exactly the SAME original sources,
whole-line assignments and pointwise witnesses. -/
theorem AtlasData.HeavyOriginalSource.mono_cap
    {W C : ℕ} {d : AtlasData W C} {Nk α e g : ℝ} {q : ℕ} {r : ℕ → ℝ} {T : ℕ → ℕ}
    {j : Fin C → ℕ} {γ : Fin C → Fin W} {R : Fin C → Po} {H : Fin W → Set Ev}
    {B : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Ln} {E : Fin W → Set Ev}
    {aL mesh width threshold densityFloor capRatio capRatio' : ℝ} {bad : Fin W → Set Ev}
    (hsource : d.HeavyOriginalSource Nk α e g q r T j γ R H B ν E aL mesh width threshold densityFloor capRatio bad)
    (hcap : capRatio ≤ capRatio') :
    d.HeavyOriginalSource Nk α e g q r T j γ R H B ν E aL mesh width threshold densityFloor capRatio' bad := by
  rcases hsource with ⟨a,code,S,U,Lines,hSm,hUm,hLm,hSF,hUF,hLA,hSL,hSU,hmass,hpos,hfit,hjets,hbad,hbase,hstrip,hfine,heff⟩
  refine ⟨a,code,S,U,Lines,hSm,hUm,hLm,hSF,hUF,hLA,hSL,hSU,hmass,hpos,hfit,hjets,hbad,hbase.trans ?_,hstrip,hfine,heff⟩
  apply MeasureTheory.Measure.le_iff.mpr
  intro Z hZ
  simp only [MeasureTheory.Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcap) le_rfl) le_rfl

end
end Submission.Obl.k4_profile_adapted_degree_reduction
