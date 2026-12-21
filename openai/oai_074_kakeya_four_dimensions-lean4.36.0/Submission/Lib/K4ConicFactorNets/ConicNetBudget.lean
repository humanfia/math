/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicNetBudget.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.ConicSliceGrid

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

def conicNetHeight (C M : ℝ) : ℝ := 1+C*2^140*M^16

def conicNetZeta (C M K : ℝ) : ℝ := (K⁻¹)^190/(2*conicNetHeight C M)

def conicNetVelocity (C M K : ℝ) : ℝ := 192*conicNetHeight C M*K^193

set_option maxRecDepth 4096 in
/-- Explicit choices discharge both conic-net budgets by fixed powers. -/
theorem conic_net_budgets (C M K : ℝ) (hC : 0 < C) (hM : 2 ≤ M) (hK : 2 ≤ K) :
    0 < conicNetZeta C M K ∧ 1 ≤ conicNetVelocity C M K ∧ K ≤ conicNetVelocity C M K ∧
    96*K^3/conicNetVelocity C M K ≤ conicNetZeta C M K ∧
    C*(2*K)^140*M^16*conicNetZeta C M K < (K⁻¹)^50 := by
  have hK0 : 0 < K := by linarith only [hK]
  have hM0 : 0 < M := by linarith only [hM]
  let H := conicNetHeight C M
  have hH : 1 ≤ H := by
    have hh : 0 ≤ C*2^140*M^16 := by positivity
    dsimp only [H,conicNetHeight]
    linarith only [hh]
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hV : K ≤ conicNetVelocity C M K := by
    change K ≤ 192*H*K^193
    calc
      _ ≤ K^193 := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K) (by norm_num : 1 ≤ 193)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [hH])
  have hroot : 96*K^3/conicNetVelocity C M K = conicNetZeta C M K := by
    change 96*K^3/(192*H*K^193) = (K⁻¹)^190/(2*H)
    rw [inv_pow]
    field_simp <;> ring
  have hid : C*(2*K)^140*M^16*conicNetZeta C M K =
      (C*2^140*M^16/(2*H))*(K⁻¹)^50 := by
    change C*(2*K)^140*M^16*((K⁻¹)^190/(2*H)) = _
    rw [mul_pow,inv_pow,inv_pow]
    field_simp
  have hratio : C*2^140*M^16/(2*H) < 1 := by
    apply (div_lt_one (by positivity : 0 < 2*H)).mpr
    have hh : 0 ≤ C*2^140*M^16 := by positivity
    dsimp only [H,conicNetHeight]
    nlinarith only [hh]
  refine ⟨?_,(by linarith only [hV,hK]),hV,hroot.le,?_⟩
  · change 0 < (K⁻¹)^190/(2*H)
    exact div_pos (pow_pos (inv_pos.mpr hK0) _) (mul_pos (by norm_num) hH0)
  · rw [hid]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio (pow_pos (inv_pos.mpr hK0) 50)

set_option maxRecDepth 4096 in
/-- The resulting two interpolation stages cost only K^(386q), with a
constant fixed by q and the resultant constant. -/
theorem exists_conic_norming_power_constant (q : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K E : ℝ), 2 ≤ K → 0 ≤ E →
      ((q : ℝ)+1)^2*E*(conicNetVelocity C₀ (conicSliceCount q) K*
        (1+conicNetVelocity C₀ (conicSliceCount q) K))^q*
        ((conicSliceCount q : ℝ)*(1+conicSliceCount q))^q ≤ C*K^(386*q)*E := by
  let M : ℝ := conicSliceCount q
  let H := conicNetHeight C₀ M
  let C : ℝ := ((q : ℝ)+1)^2*(2*(192*H)^2)^q*(M*(1+M))^q
  have hM : 2 ≤ M := by
    change (2 : ℝ) ≤ conicSliceCount q
    exact_mod_cast conicSliceCount_ge_two q
  have hM0 : 0 < M := by linarith only [hM]
  have hH0 : 0 < H := by dsimp only [H,conicNetHeight]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro K E hK hE
  let V := conicNetVelocity C₀ M K
  have hV : 1 ≤ V := (conic_net_budgets C₀ M K hC₀ hM hK).2.1
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hbase : V*(1+V) ≤ (2*(192*H)^2)*K^386 := by
    calc
      _ ≤ V*(2*V) := mul_le_mul_of_nonneg_left (by linarith only [hV]) hV0
      _ = _ := by dsimp only [V,conicNetVelocity,H]; ring
  have hpow := pow_le_pow_left₀ (mul_nonneg hV0 (by linarith only [hV0])) hbase q
  change ((q : ℝ)+1)^2*E*(V*(1+V))^q*(M*(1+M))^q ≤ C*K^(386*q)*E
  calc
    _ ≤ ((q : ℝ)+1)^2*E*((2*(192*H)^2)*K^386)^q*(M*(1+M))^q := by
      gcongr
    _ = _ := by dsimp only [C]; ring

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
