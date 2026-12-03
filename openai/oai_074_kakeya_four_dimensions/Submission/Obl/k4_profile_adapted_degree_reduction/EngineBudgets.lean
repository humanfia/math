import Submission.Obl.k4_profile_adapted_degree_reduction.EngineWindowPowers

namespace Submission.Obl.k4_profile_adapted_degree_reduction

noncomputable section

def engineSmallConstant (q : ℕ) (H C : ℝ) : ℝ :=
  min (1/2) (min (1/(4*(H*C+1)))
    (min (1/(102400*((q : ℝ)+1)*(C+1)))
      (1/(512*((q : ℝ)+1)*(2*(q : ℝ)+1)))))

theorem engineSmallConstant_bounds (q : ℕ) (hq : 2 ≤ q) {H C : ℝ} (hH : 0 ≤ H) (hC : 1 ≤ C) :
    0 < engineSmallConstant q H C ∧ engineSmallConstant q H C ≤ 1 ∧
    H*C*engineSmallConstant q H C < 1 ∧
    51200*(q : ℝ)*C*engineSmallConstant q H C < 1 ∧
    256*(q : ℝ)*(2*(q : ℝ)+1)*engineSmallConstant q H C ≤ 1 := by
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hC0 : 0 < C := by linarith
  let c := engineSmallConstant q H C
  have hc : 0 < c := by dsimp only [c,engineSmallConstant]; positivity
  have hc1 : c ≤ 1/2 := min_le_left _ _
  have hcH : c ≤ 1/(4*(H*C+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hcP : c ≤ 1/(102400*((q : ℝ)+1)*(C+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcV : c ≤ 1/(512*((q : ℝ)+1)*(2*(q : ℝ)+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hHmul := (le_div_iff₀ (show 0 < 4*(H*C+1) by positivity)).mp hcH
  have hPmul := (le_div_iff₀ (show 0 < 102400*((q : ℝ)+1)*(C+1) by positivity)).mp hcP
  have hVmul := (le_div_iff₀ (show 0 < 512*((q : ℝ)+1)*(2*(q : ℝ)+1) by positivity)).mp hcV
  have hcmpP : 51200*(q : ℝ)*C < 102400*((q : ℝ)+1)*(C+1) := by nlinarith
  have hcmpV : 256*(q : ℝ)*(2*(q : ℝ)+1) ≤ 512*((q : ℝ)+1)*(2*(q : ℝ)+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨hc,by linarith only [hc1],by nlinarith only [hHmul,hc],?_,?_⟩
  · exact (mul_lt_mul_of_pos_right hcmpP hc).trans_le (by nlinarith only [hPmul])
  · exact (mul_le_mul_of_nonneg_right hcmpV hc.le).trans (by nlinarith only [hVmul])

/-- One degree-dependent choice of the step and gain ceilings supplies
all precision comparisons required by powered discovery and restoration. -/
theorem engine_parameter_budgets (q : ℕ) (hq : 2 ≤ q) {H C κ₁ e L step gain : ℝ}
    (hH : 0 ≤ H) (hC : 1 ≤ C) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (hL : 0 < L) (hstep : 0 < step)
    (hstepSmall : step ≤ engineSmallConstant q H C) (hgain : 0 < gain)
    (hgainSmall : gain ≤ engineSmallConstant q H C*e*κ₁^3) :
    let g := step*(gain*L)
    let t := e*κ₁*L/32
    0 < g ∧ 0 < t ∧ (2*(q : ℝ)+1)*g ≤ t/(8*(q : ℝ)) ∧
      H*C*g < gain*L ∧ 100*gain*L/κ₁^2 < t/(16*(q : ℝ)*C) := by
  intro g t
  obtain ⟨hc,hc1,hHC,hP,hV⟩ := engineSmallConstant_bounds q hq hH hC
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hC0 : 0 < C := by linarith
  let c := engineSmallConstant q H C
  have hGL : 0 < gain*L := mul_pos hgain hL
  have hProd : 0 < e*κ₁^3*L := by positivity
  have hEL : 0 < e*κ₁*L := by positivity
  have hGainL : gain*L ≤ c*(e*κ₁^3*L) := by
    calc
      _ ≤ (c*e*κ₁^3)*L := mul_le_mul_of_nonneg_right hgainSmall hL.le
      _ = _ := by ring
  have hκ2 : κ₁^2 ≤ 1 := pow_le_one₀ hκ.le hκ1
  have hκ3 : κ₁^3 ≤ κ₁ := by nlinarith
  have hGainL' : gain*L ≤ c*(e*κ₁*L) := hGainL.trans (by gcongr)
  have hStep1 : step ≤ 1 := hstepSmall.trans hc1
  have hgStep : g ≤ gain*L := by dsimp only [g]; exact mul_le_of_le_one_left hGL.le hStep1
  have hCoefV : (2*(q : ℝ)+1)*c ≤ 1/(256*(q : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 256*(q : ℝ))).mpr
    nlinarith only [hV]
  have hVelocity : (2*(q : ℝ)+1)*g ≤ t/(8*(q : ℝ)) := by
    calc
      _ ≤ (2*(q : ℝ)+1)*(gain*L) := mul_le_mul_of_nonneg_left hgStep (by positivity)
      _ ≤ (2*(q : ℝ)+1)*(c*(e*κ₁*L)) := mul_le_mul_of_nonneg_left hGainL' (by positivity)
      _ = ((2*(q : ℝ)+1)*c)*(e*κ₁*L) := by ring
      _ ≤ (1/(256*(q : ℝ)))*(e*κ₁*L) := mul_le_mul_of_nonneg_right hCoefV hEL.le
      _ = t/(8*(q : ℝ)) := by dsimp only [t]; field_simp; ring
  have hSmall : H*C*g < gain*L := by
    have hh : H*C*step < 1 := (mul_le_mul_of_nonneg_left hstepSmall (by positivity)).trans_lt hHC
    dsimp only [g]
    calc
      _ = (H*C*step)*(gain*L) := by ring
      _ < 1*(gain*L) := mul_lt_mul_of_pos_right hh hGL
      _ = gain*L := one_mul _
  have hScaled : (51200*(q : ℝ)*C)*(gain*L) < e*κ₁^3*L := by
    calc
      _ ≤ (51200*(q : ℝ)*C)*(c*(e*κ₁^3*L)) := mul_le_mul_of_nonneg_left hGainL (by positivity)
      _ = (51200*(q : ℝ)*C*c)*(e*κ₁^3*L) := by ring
      _ < 1*(e*κ₁^3*L) := mul_lt_mul_of_pos_right hP hProd
      _ = _ := one_mul _
  have hPrecision : 100*gain*L/κ₁^2 < t/(16*(q : ℝ)*C) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < κ₁^2) (by positivity : 0 < 16*(q : ℝ)*C)).mpr
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    convert hScaled using 1 <;> ring
  exact ⟨by dsimp only [g]; positivity,by dsimp only [t]; positivity,hVelocity,hSmall,hPrecision⟩

theorem engine_time_from_clock {e κ₁ L clock : ℝ}
    (he : 0 < e) (hκ : 0 < κ₁) (hL : 0 < L) (hclock : κ₁*L/8 ≤ clock) :
    e*κ₁*L/32 ≤ (e/2)*clock := by
  have hh := mul_le_mul_of_nonneg_left hclock (show 0 ≤ e/2 by positivity)
  have hp : 0 < e*κ₁*L := by positivity
  nlinarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
