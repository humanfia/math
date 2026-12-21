/- Adapted from: here:o250
Session x0877. -/
import Submission.Lib.K4CommonFieldCore.FieldPowerCalibration
import Submission.Lib.K4CommonFieldCore.FieldFrostmanScales
import Submission.Lib.K4CommonFieldCore.FieldPowerReturn

namespace Submission.Lib.K4CommonFieldCore.FieldPower

noncomputable def powerScales (S A θ η N χb χv : ℝ) : FieldScales :=
  let H := N^(2*η)
  let G := H^(gapExponent S)
  let Z := H^200*G^10
  scales H G Z (N^(-(1000*(A+θ)))) (N^(-10*(A+θ))/Z^10) (N^(-θ)) χb χv

theorem large_parameter_eq {N S η : ℝ} (hN : 0 < N) :
    (N^(2*η))^200*((N^(2*η))^(gapExponent S))^10 =
      N^(2*totalExponent S*η) := by
  rw [← Real.rpow_mul hN.le (2*η) (gapExponent S),
    ← Real.rpow_mul_natCast hN.le (2*η) 200,
    ← Real.rpow_mul_natCast hN.le (2*η*gapExponent S) 10,← Real.rpow_add hN]
  congr 1
  dsimp [totalExponent]
  ring

set_option maxRecDepth 4096 in
/-- A complete numerical calibration, with the fine depth fixed to the
universal constant one thousand before the coarse scales are chosen. -/
theorem exists_asymptotic_scales {S A θ ε : ℝ}
    (hS : 0 < S) (hA : 0 < A) (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ χb χv : ℝ, N^(-A) ≤ χb → N^(-A) ≤ χv →
        let p := powerScales S A θ η N χb χv
        p.Valid ∧ p.δ ≤ p.γ+p.δ ∧ p.γ+p.δ ≤ 1 ∧
          p.H*(p.γ+p.δ)^S ≤ p.bdir ∧
          p.δ ≤ p.r+2*p.δ ∧ p.r+2*p.δ ≤ 1 ∧
          p.H*(p.r+2*p.δ)^S ≤ p.bfar ∧
          p.coefficientBound ≤ N^ε ∧ p.finalError ≤ N^ε*p.e ∧
          p.E ≤ N^ε*p.e ∧ N^(-ε) ≤ N^(-η)*(p.m/2) := by
  obtain ⟨η,hη,hηε,hbudget,hsmall⟩ := choose_loss hS hA hθ hε
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by positivity : 0 < 2*η)).eventually_ge_atTop 2)
  refine ⟨η,hη,hηε,max 2 N₁,le_max_left _ _,?_⟩
  intro N hNN χb χv hχb hχv
  have hN : 2 ≤ N := (le_max_left _ _).trans hNN
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := by linarith only [hN]
  have hH : 2 ≤ N^(2*η) := hN₁ N ((le_max_right _ _).trans hNN)
  let H := N^(2*η)
  let G := H^(gapExponent S)
  let Z := H^200*G^10
  let δ := N^(-(1000*(A+θ)))
  let e := N^(-θ)
  let ω := N^(-10*(A+θ))/Z^10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hω : 0 < ω := by dsimp [ω,Z,H,G]; positivity
  obtain ⟨hG,hδω,hωe,hω1,hchart,hvel,hδG,hδZ⟩ :=
    power_mesh_conditions hS hA hθ hη hN hH hsmall
  let p := powerScales S A θ η N χb χv
  have hp : p.Valid := valid_scales hH hG (le_refl Z) hδ hω he
    ((Real.rpow_pos_of_pos hN0 _).trans_le hχb)
    ((Real.rpow_pos_of_pos hN0 _).trans_le hχv)
    hδω hωe hω1 (hchart.trans hχb) (hvel.trans hχv)
  obtain ⟨hdirlo,hdirhi,hdir,hfarlo,hfarhi,hfar⟩ :=
    frostman_radii hH hS (show G=H^(1+10/S) by rfl) (le_refl Z) hδ hδG hδZ
  obtain ⟨hcoef,hfinal,hsecond,hmass⟩ :=
    return_budgets (δ:=δ) (ω:=ω) (χb:=χb) (χv:=χv) hH hG (le_refl Z) he.le
  have hZform : Z=N^(2*totalExponent S*η) := large_parameter_eq hN0
  have hZ20 : Z^20=N^(40*totalExponent S*η) := by
    rw [hZform,← Real.rpow_mul_natCast hN0.le (2*totalExponent S*η) 20]
    congr 1
    ring
  have hpower : Z^20 ≤ N^ε := by
    rw [hZ20]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hbudget,hη])
  have hrestore : N^(-ε) ≤ N^(-η)*(p.m/2) := by
    calc N^(-ε) ≤ N^(-η-40*totalExponent S*η) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hbudget])
      _ = N^(-η)*(1/Z^20) := by
        rw [hZ20,one_div,← Real.rpow_neg hN0.le,← Real.rpow_add hN0]
        congr 1
      _ ≤ N^(-η)*(p.m/2) := mul_le_mul_of_nonneg_left hmass (by positivity)
  exact ⟨hp,hdirlo,hdirhi,hdir,hfarlo,hfarhi,hfar,hcoef.trans hpower,
    hfinal.trans (mul_le_mul_of_nonneg_right hpower he.le),
    hsecond.trans (mul_le_mul_of_nonneg_right hpower he.le),hrestore⟩

end Submission.Lib.K4CommonFieldCore.FieldPower
