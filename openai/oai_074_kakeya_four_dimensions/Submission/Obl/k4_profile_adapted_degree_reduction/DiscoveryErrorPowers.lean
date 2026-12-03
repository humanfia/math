import Submission.Obl.k4_profile_adapted_degree_reduction.VelocityPowerBounds

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter
open ConicEngine

noncomputable section

/-- A small fit residual controls the actual cleared row with only two
powers of the chart slack. -/
theorem rowBound_small_residual {Cm kap eps x : ℝ} (hCm : 0 < Cm) (hkap : 1 ≤ kap)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hx : 0 ≤ x) (hxSmall : x ≤ 10*eps) :
    rowBound Cm kap kap x 0+eps ≤ (610*Cm^2+40*Cm+81)*kap^2*eps := by
  have hk0 : 0 ≤ kap := by linarith
  have hk2 : kap ≤ kap^2 := by nlinarith
  have he2 : eps^2 ≤ eps := by nlinarith
  have htail : kap*eps^2 ≤ kap^2*eps :=
    mul_le_mul hk2 he2 (by positivity) (by positivity)
  calc
    _ ≤ rowBound Cm kap kap (10*eps) 0+eps := by
      dsimp only [rowBound]
      gcongr
    _ = (10*Cm^2+40*Cm+80)*kap^2*eps+600*Cm^2*(kap*eps^2)+eps := by
      dsimp only [rowBound]
      ring
    _ ≤ (10*Cm^2+40*Cm+80)*kap^2*eps+600*Cm^2*(kap^2*eps)+kap^2*eps := by
      gcongr
      nlinarith
    _ = _ := by ring

/-- The five native tests have errors below the engine precision, at a
uniform eventual cutoff before all future atlas coefficients and clocks. -/
theorem eventually_discovery_test_errors (q : ℕ) (hq : 2 ≤ q)
    {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (hgt : 4*g ≤ t) :
    ∀ᶠ N : ℝ in atTop, ∀ (α rr e z : ℝ), 0 ≤ α → α ≤ g → t ≤ (e/2)*z →
      let Efit := N^α*δ N (rr+e*z)
      let delta := δ N rr
      let eps := N^(-t)
      let target := N^(-t/(16*(q : ℝ)))
      9*(rowBound (ConicEngine.HiddenNative.rowCm q) (N^α) (N^α) (5*Efit/delta) 0+eps) ≤ target ∧
      27*(pureJetConstant q hq 3*Efit/delta+eps) ≤ target ∧
      5*Efit/delta+eps ≤ target := by
  let Cm := ConicEngine.HiddenNative.rowCm q
  let Cj := pureJetConstant q hq 3
  let Cr := 9*(610*Cm^2+40*Cm+81)
  let Cc := 27*(2*Cj+1)
  let target := -t/(16*(q : ℝ))
  have hCm : 0 < Cm := ConicEngine.HiddenNative.rowCm_pos q
  have hCj : 0 < Cj := pureJetConstant_pos q hq 3
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have htarg : -t/2 < target := by
    dsimp only [target]
    have hh : t/(16*(q : ℝ)) < t/2 := by
      exact (div_lt_div_iff₀ (by positivity : 0 < 16*(q : ℝ)) (by norm_num : (0:ℝ) < 2)).mpr
        (by nlinarith)
    simpa only [neg_div] using neg_lt_neg hh
  have hrowgap : 2*g-t < target := by linarith
  have hcgap : -t < target := by linarith
  have hRow := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le Cr hrowgap
  have hCubic := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le Cc hcgap
  have hFit := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 11 hcgap
  filter_upwards [eventually_ge_atTop (2 : ℝ),hRow,hCubic,hFit] with N hN2 hRow hCubic hFit
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  intro α rr e z hα hαg hclock
  dsimp only
  let E := (N^α*δ N (rr+e*z))/δ N rr
  let eps := N^(-t)
  have hE0 : 0 ≤ E := by dsimp [E,δ]; positivity
  have heps : 0 < eps := Real.rpow_pos_of_pos hN0 _
  have heps1 : eps ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have hkap : 1 ≤ N^α := Real.one_le_rpow hN hα
  have hNg : 1 ≤ N^g := Real.one_le_rpow hN hg.le
  have hNa : N^α ≤ N^g := Real.rpow_le_rpow_of_exponent_le hN hαg
  have hE : E ≤ 2*eps := by
    have hr := Submission.Obl.k4_finite_affine_parent_sources.delta_ratio_le_power
      (a := rr) (b := rr+e*z) (unit := 1) (L := 1) (R := 2*t) hN (by nlinarith)
    simp only [one_mul,Real.rpow_one] at hr
    calc
      _ = N^α*(δ N (rr+e*z)/δ N rr) := by dsimp only [E]; ring
      _ ≤ N^g*(2*N^(-(2*t))) := mul_le_mul hNa hr (by positivity) (by positivity)
      _ = 2*N^(g-2*t) := by
        rw [show g-2*t = g+(-(2*t)) by ring,Real.rpow_add hN0]
        ring
      _ ≤ 2*eps := by dsimp only [eps]; gcongr; linarith
  have hrow := rowBound_small_residual hCm hkap heps.le heps1
    (show 0 ≤ 5*E by positivity) (show 5*E ≤ 10*eps by linarith)
  have hRowPower : 9*(rowBound Cm (N^α) (N^α) (5*E) 0+eps) ≤ Cr*N^(2*g-t) := by
    calc
      _ ≤ 9*((610*Cm^2+40*Cm+81)*(N^α)^2*eps) := mul_le_mul_of_nonneg_left hrow (by norm_num)
      _ ≤ 9*((610*Cm^2+40*Cm+81)*(N^g)^2*eps) := by gcongr
      _ = _ := by
        dsimp only [Cr,eps]
        rw [← Real.rpow_mul_natCast hN0.le]
        rw [show 2*g-t = g*(2 : ℕ)+(-t) by norm_num; ring,Real.rpow_add hN0]
        ring
  have hCubicPower : 27*(Cj*E+eps) ≤ Cc*N^(-t) := by
    dsimp only [Cc,eps]
    nlinarith
  have hFitPower : 5*E+eps ≤ 11*N^(-t) := by dsimp only [eps]; linarith
  refine ⟨?_,?_,?_⟩
  · convert hRowPower.trans hRow using 1 <;> dsimp only [E,eps,Cm,Cj] <;> ring
  · convert hCubicPower.trans hCubic using 1 <;> dsimp only [E,eps,Cm,Cj] <;> ring
  · convert hFitPower.trans hFit using 1 <;> dsimp only [E,eps,Cm,Cj] <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
