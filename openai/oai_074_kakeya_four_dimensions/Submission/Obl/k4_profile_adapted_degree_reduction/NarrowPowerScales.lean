import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateNonflat
import Submission.Obl.k4_profile_density_bounds.Common

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Filter

noncomputable section

/-- The actual numeric hypotheses of the original-source narrow certificate
at the explicit polynomial mesh and finite slope palette. -/
structure NarrowPowerScaleFacts (N : ℝ) (q : ℕ) (α g u : ℝ) : Prop where
  velocity_pos : 0 < δ N u
  mesh_pos : 0 < N^(-(narrowPowerCost q : ℝ)*g)
  palette_pos : 0 < ⌈N^(((narrowPowerCost q : ℝ)+1)*g)⌉₊
  row_one : 1 ≤ N^(3*u)
  round_one : 1 ≤ N^(2*g)
  row : 4*N^α ≤ N^(3*u)
  small : 2*(N^(-(narrowPowerCost q : ℝ)*g)+
    4*N^(-(narrowPowerCost q : ℝ)*g)+
    4*N^α*(⌈N^(((narrowPowerCost q : ℝ)+1)*g)⌉₊ : ℝ)⁻¹) ≤ 1
  separation : (N^(3*u))⁻¹ ≤ N^(-3*u)
  velocity_scale : N^α*(2*N^(-(narrowPowerCost q : ℝ)*g)+2*N^(-3*u)) ≤ δ N u

/-- All geometric budgets are uniform in the later atlas slack `0 ≤ α ≤ u`.
Only the fixed positive angular scale and determinant gain enter the cutoff. -/
theorem eventually_narrow_power_scales (q : ℕ) {g u : ℝ}
    (hu : 0 < u) (hug : u ≤ g) :
    ∀ᶠ N : ℝ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ u → NarrowPowerScaleFacts N q α g u := by
  have hg : 0 < g := hu.trans_le hug
  have hcost : (3 : ℝ) ≤ narrowPowerCost q := by
    unfold narrowPowerCost
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hcg : 0 < (narrowPowerCost q : ℝ)*g := mul_pos (by linarith) hg
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hu).eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop hcg).eventually_ge_atTop (18 : ℝ)] with N hN2 h4 h18
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  intro α hα hαu
  have hαg := hαu.trans hug
  have hpalette := narrow_palette_mesh_bound (h := (narrowPowerCost q : ℝ)*g) hN hαg
  have hexp : (narrowPowerCost q : ℝ)*g+g = ((narrowPowerCost q : ℝ)+1)*g := by ring
  have hneg : -((narrowPowerCost q : ℝ)*g) = -(narrowPowerCost q : ℝ)*g := by ring
  rw [hexp, hneg] at hpalette
  have hNu : 1 ≤ N^u := Real.one_le_rpow hN hu.le
  have hNαu : N^α ≤ N^u := Real.rpow_le_rpow_of_exponent_le hN hαu
  have hN2u : N^u ≤ N^(2*u) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hrow : 4*N^α ≤ N^(3*u) := by
    have he : N^u*N^(2*u) = N^(3*u) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    calc
      _ ≤ N^(2*u)*N^u := mul_le_mul (h4.trans hN2u) hNαu (by positivity) (by positivity)
      _ = _ := by rw [mul_comm]; exact he
  have hmesh : N^(-(narrowPowerCost q : ℝ)*g) ≤ N^(-3*u) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  have hsmall : 18*N^(-(narrowPowerCost q : ℝ)*g) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right h18
      (Real.rpow_nonneg hN0.le (-(narrowPowerCost q : ℝ)*g))
    rw [← Real.rpow_add hN0] at hh
    simpa only [show (narrowPowerCost q : ℝ)*g + -(narrowPowerCost q : ℝ)*g = 0 by ring,
      Real.rpow_zero] using hh
  refine ⟨by dsimp only [δ]; positivity, by positivity, hpalette.1,
    Real.one_le_rpow hN (by positivity), Real.one_le_rpow hN (by positivity),
    hrow, ?_, ?_, ?_⟩
  · nlinarith [hpalette.2]
  · rw [← Real.rpow_neg hN0.le, neg_mul]
  · obtain ⟨hδ, -⟩ := Submission.Obl.k4_profile_density_bounds.width_bounds hN0 u
    apply le_trans _ hδ
    calc
      _ ≤ N^u*(4*N^(-3*u)) := by gcongr <;> linarith
      _ = 4*N^(-2*u) := by
        have he : N^u*N^(-3*u) = N^(-2*u) := by
          rw [← Real.rpow_add hN0]
          congr 1
          ring
        calc
          _ = 4*(N^u*N^(-3*u)) := by ring
          _ = _ := by rw [he]
      _ ≤ N^(-u) := by
        have hh := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le (-2*u))
        rw [← Real.rpow_add hN0] at hh
        simpa only [show u + -2*u = -u by ring] using hh

/-- Original angular and pure-density power windows pay the heavy-state ball
budget at shares and retained strip fractions `N^(-20α)`. -/
theorem eventually_narrow_ball_power_budget (q : ℕ) {S u ζ α : ℝ}
    (hgap : 60*α+2*ζ < S*u) :
    ∀ᶠ N : ℝ in atTop, ∀ fL : ℝ,
      ((q+1 : ℕ) : ENNReal)*9*
        ((ENNReal.ofReal (N^(-fL-S*u+ζ))/ENNReal.ofReal (N^(-fL-ζ)))/
          ENNReal.ofReal (N^(-20*α))) ≤
        ENNReal.ofReal (N^(-20*α))*ENNReal.ofReal (N^(-20*α)) := by
  have hevent := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le
    (9*((q : ℝ)+1)) (show -S*u+2*ζ+20*α < -40*α by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hevent] with N hN hh
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  intro fL
  have hr : (N^(-fL-S*u+ζ)/N^(-fL-ζ))/N^(-20*α) = N^(-S*u+2*ζ+20*α) := by
    rw [← Real.rpow_sub hN0, ← Real.rpow_sub hN0]
    congr 1
    ring
  have hr' : N^(-20*α)*N^(-20*α) = N^(-40*α) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hreal : ((q : ℝ)+1)*9*((N^(-fL-S*u+ζ)/N^(-fL-ζ))/N^(-20*α)) ≤
      N^(-20*α)*N^(-20*α) := by rw [hr, hr']; nlinarith [hh]
  have hcast := ENNReal.ofReal_le_ofReal hreal
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_add, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one] using hcast

end
end Submission.Obl.k4_profile_adapted_degree_reduction
