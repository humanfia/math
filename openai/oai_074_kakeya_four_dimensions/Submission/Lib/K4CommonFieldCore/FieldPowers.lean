/- Adapted from: here:o250
Session x0877. -/
import Submission.Lib.K4CommonFieldCore.FieldScales

namespace Submission.Lib.K4CommonFieldCore.FieldPower

/-- All fixed numerical constants and modest monomials fit into one
large power parameter. This is independent of the Frostman exponent. -/
theorem constant_monomial_le {H G Z : ℝ} (hH : 2 ≤ H) (hG : 1 ≤ G)
    (hZ : H^200*G^10 ≤ Z) (c : ℝ) (n m k : ℕ)
    (hn : k+n ≤ 200) (hm : m ≤ 10) (hc : c ≤ (2 : ℝ)^k) :
    c*H^n*G^m ≤ Z := by
  have hH1 : 1 ≤ H := by linarith
  have hconst : c ≤ H^k := hc.trans (pow_le_pow_left₀ (by norm_num) hH k)
  calc c*H^n*G^m ≤ H^k*H^n*G^m := by gcongr
    _ = H^(k+n)*G^m := by rw [pow_add]
    _ ≤ H^200*G^10 := mul_le_mul (pow_le_pow_right₀ hH1 hn) (pow_le_pow_right₀ hG hm)
        (by positivity) (by positivity)
    _ ≤ Z := hZ

theorem density_lower {H : ℝ} (hH : 2 ≤ H) :
    H⁻¹^3 ≤ H⁻¹^2-H⁻¹^4 := by
  have hH0 : 0 < H := by linarith
  have hρ0 : 0 ≤ H⁻¹ := (inv_pos.mpr hH0).le
  have hρ1 : H⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ hH0 (by norm_num)]
    simpa using hH
  have hB : 0 ≤ 1-H⁻¹-H⁻¹^2 := by
    nlinarith [mul_nonneg hρ0 (sub_nonneg.mpr hρ1)]
  nlinarith [mul_nonneg (sq_nonneg H⁻¹) hB]

theorem palette_half_budget {H : ℝ} (hH : 2 ≤ H) : 4*H*H⁻¹^4 ≤ 1 := by
  have hH0 : 0 < H := by linarith
  have hcube : 4 ≤ H^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hH 3
    norm_num at hh
    linarith
  have hmul : 4*H ≤ H^4 := by
    nlinarith [mul_nonneg hH0.le (sub_nonneg.mpr hcube)]
  rw [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos hH0 4)]
  exact hmul

theorem frame_bounds {H G Z : ℝ} (hH : 2 ≤ H) (hG : 1 ≤ G) (hZ : H^200*G^10 ≤ Z) :
    2 ≤ Z ∧ 1 ≤ H^6*G ∧ H^10*G ≤ Z ∧ 2*H ≤ Z ∧
      95*H^11*G ≤ Z ∧ 36*H ≤ Z ∧ 12*H^6*G ≤ Z ∧ 2*H^20*G^2 ≤ Z := by
  have hH1 : 1 ≤ H := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [pow_zero,mul_one] using constant_monomial_le hH hG hZ 2 0 0 1
      (by norm_num) (by norm_num) (by norm_num)
  · calc (1 : ℝ) = 1*1 := by ring
      _ ≤ H^6*G := mul_le_mul (one_le_pow₀ hH1) hG (by norm_num) (by positivity)
  · simpa only [one_mul,pow_one] using constant_monomial_le hH hG hZ 1 10 1 0
      (by norm_num) (by norm_num) (by norm_num)
  · simpa only [pow_one,pow_zero,mul_one] using constant_monomial_le hH hG hZ 2 1 0 1
      (by norm_num) (by norm_num) (by norm_num)
  · simpa only [pow_one] using constant_monomial_le hH hG hZ 95 11 1 7
      (by norm_num) (by norm_num) (by norm_num)
  · simpa only [pow_one,pow_zero,mul_one] using constant_monomial_le hH hG hZ 36 1 0 6
      (by norm_num) (by norm_num) (by norm_num)
  · simpa only [pow_one] using constant_monomial_le hH hG hZ 12 6 1 4
      (by norm_num) (by norm_num) (by norm_num)
  · exact constant_monomial_le hH hG hZ 2 20 2 1 (by norm_num) (by norm_num) (by norm_num)

theorem row_error_bounds {H G Z e : ℝ} (hH : 2 ≤ H) (hG : 1 ≤ G)
    (hZ : H^200*G^10 ≤ Z) (he : 0 ≤ e) :
    3*((1+4*H)*e)+16*((1+4*H)*e)*(H^10*G)/Z⁻¹ ≤ Z^2*e ∧
      e+7*((1+4*H)*e) ≤ Z^2*e := by
  obtain ⟨hZ2,hB1,hK,haxes,h95,h36,h12,hbeta⟩ := frame_bounds hH hG hZ
  have hH1 : 1 ≤ H := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hrow : (1+4*H)*e ≤ 5*H*e := mul_le_mul_of_nonneg_right (by linarith) he
  have hsmall : H ≤ H^11*G*Z := by
    calc H = H^1 := by ring
      _ ≤ H^11 := pow_le_pow_right₀ hH1 (by norm_num)
      _ ≤ H^11*G := le_mul_of_one_le_right (by positivity) hG
      _ ≤ H^11*G*Z := le_mul_of_one_le_right (by positivity) hZ1
  constructor
  · rw [div_inv_eq_mul]
    calc _ ≤ 3*(5*H*e)+16*(5*H*e)*(H^10*G)*Z := by gcongr
      _ = 15*H*e+80*H^11*G*Z*e := by ring
      _ ≤ 95*H^11*G*Z*e := by nlinarith [mul_le_mul_of_nonneg_right hsmall he]
      _ = (95*H^11*G)*(Z*e) := by ring
      _ ≤ Z*(Z*e) := mul_le_mul_of_nonneg_right h95 (mul_nonneg hZ0 he)
      _ = Z^2*e := by ring
  · calc e+7*((1+4*H)*e) ≤ e+7*(5*H*e) := by gcongr
      _ ≤ (36*H)*e := by nlinarith [mul_nonneg (sub_nonneg.mpr hH1) he]
      _ ≤ Z*e := mul_le_mul_of_nonneg_right h36 he
      _ ≤ Z^2*e := mul_le_mul_of_nonneg_right (by nlinarith) he

noncomputable def scales (H G Z δ ω e χb χv : ℝ) : FieldScales where
  H := H
  δ := δ
  e := e
  χb := χb
  χv := χv
  γ := G⁻¹
  ω := ω
  ζ := Z⁻¹
  B := H^6*G
  K := H^10*G
  Kβ := Z^2
  r := Z⁻¹
  bdir := H⁻¹^4
  bfar := H⁻¹^4
  m := (H*Z)⁻¹
  E := Z^4*e

theorem density_cube_lower {H : ℝ} (hH : 2 ≤ H) :
    1/((37:ℝ)^6*H^15) ≤ ((H⁻¹^2-H⁻¹^4)/(37*H)^2)^3 := by
  have hH0 : 0 < H := by linarith
  have hden : 0 < (37*H)^2 := by positivity
  calc _ = (H⁻¹^3/(37*H)^2)^3 := by field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (density_lower hH) hden.le) 3

theorem interpolation_mass_budgets {H G Z ω : ℝ} (hH : 2 ≤ H) (hG : 1 ≤ G)
    (hZ : H^200*G^10 ≤ Z) (hω : ω ≤ Z⁻¹) :
    2*(144*H*(2*H)^2)^2*(7*(H^6*G))^3*4*(Z⁻¹+ω) ≤
        ((H⁻¹^2-H⁻¹^4)/(37*H)^2)^3 ∧
      (H*Z)⁻¹ ≤ ((H⁻¹^2-H⁻¹^4)/(37*H)^2)^3 /
        (2*(144*H*(2*H)^2)^2*(7*(H^6*G))^4) := by
  have hH0 : 0 < H := by linarith
  have hG0 : 0 < G := by linarith
  have hZ2 := (frame_bounds hH hG hZ).1
  have hZ0 : 0 < Z := by linarith
  have hD := density_cube_lower hH
  constructor
  · have hC : (16*576^2*7^3*37^6:ℝ)*H^39*G^3 ≤ Z :=
      constant_monomial_le hH hG hZ _ 39 3 64 (by norm_num) (by norm_num) (by norm_num)
    calc _ ≤ 2*(144*H*(2*H)^2)^2*(7*(H^6*G))^3*4*(2*Z⁻¹) := by gcongr; linarith
      _ = (16*576^2*7^3:ℝ)*H^24*G^3/Z := by ring
      _ ≤ 1/((37:ℝ)^6*H^15) := by
        apply (div_le_div_iff₀ hZ0 (by positivity)).mpr
        convert hC using 1 <;> ring
      _ ≤ _ := hD
  · have hC : (2*576^2*7^4*37^6:ℝ)*H^44*G^4 ≤ Z :=
      constant_monomial_le hH hG hZ _ 44 4 64 (by norm_num) (by norm_num) (by norm_num)
    calc
      (H*Z)⁻¹ ≤ 1/((2*576^2*7^4*37^6:ℝ)*H^45*G^4) := by
        rw [inv_eq_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        calc _ = H*((2*576^2*7^4*37^6:ℝ)*H^44*G^4) := by ring
          _ ≤ H*Z := mul_le_mul_of_nonneg_left hC hH0.le
      _ = (1/((37:ℝ)^6*H^15))/(2*(144*H*(2*H)^2)^2*(7*(H^6*G))^4) := by
        field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right hD (by positivity)

/-- A purely algebraic scale choice. The fine depth and the grid mesh enter
only through the displayed four mesh inequalities. -/
theorem valid_scales {H G Z δ ω e χb χv : ℝ}
    (hH : 2 ≤ H) (hG : 1 ≤ G) (hZ : H^200*G^10 ≤ Z)
    (hδ : 0 < δ) (hω : 0 < ω) (he : 0 < e) (hχb : 0 < χb) (hχv : 0 < χv)
    (hδω : δ ≤ ω/(H^3*G)) (hωe : ω ≤ e/Z^10) (hω1 : ω ≤ 1/Z^10)
    (hchart : 8*H*ω ≤ χb) (hvelocity : δ ≤ χv) :
    (scales H G Z δ ω e χb χv).Valid := by
  obtain ⟨hZ2,hB1,hKZ,haxesZ,h95,h36,h12,hbeta⟩ := frame_bounds hH hG hZ
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hG0 : 0 < G := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZsq : Z ≤ Z^2 := by nlinarith only [hZ2]
  have hZ10 : 1 ≤ Z^10 := one_le_pow₀ hZ1
  have hωle1 : ω ≤ 1 := hω1.trans (div_le_self (by norm_num) hZ10)
  have hωlee : ω ≤ e := hωe.trans (div_le_self he.le hZ10)
  have hωinv : ω ≤ Z⁻¹ := by
    calc ω ≤ 1/Z^10 := hω1
      _ ≤ 1/Z := one_div_le_one_div_of_le hZ0
        (show Z ≤ Z^10 by simpa only [pow_one] using pow_le_pow_right₀ hZ1 (show 1 ≤ 10 by norm_num))
      _ = Z⁻¹ := by rw [one_div]
  have hHG1 : 1 ≤ H^3*G := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH1) hG
  have hδleω : δ ≤ ω := hδω.trans (div_le_self hω.le hHG1)
  have hHcube : 1+2*H ≤ H^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hH 2
    norm_num at hh
    nlinarith only [hH,mul_nonneg hH0.le (show 0 ≤ H^2-4 by linarith only [hh])]
  have hshift : δ*(1+2*H)/G⁻¹ ≤ ω := by
    rw [div_inv_eq_mul]
    calc δ*(1+2*H)*G ≤ δ*H^3*G := by gcongr
      _ = δ*(H^3*G) := by ring
      _ ≤ ω := (le_div_iff₀ (by positivity)).mp hδω
  have hmodel : H*(1+H^6*G+ω) ≤ H^10*G := by
    calc H*(1+H^6*G+ω) ≤ H*(H^6*G+H^6*G+H^6*G) := by gcongr; linarith only [hB1,hωle1]
      _ = 3*H^7*G := by ring
      _ ≤ H^10*G := by
        have hh : 3 ≤ H^3 := by linarith only [hH,hHcube]
        calc 3*H^7*G = 3*(H^7*G) := by ring
          _ ≤ H^3*(H^7*G) := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = H^10*G := by ring
  have hbox : 2*H*(1+2*H)/G⁻¹ ≤ H^6*G := by
    rw [div_inv_eq_mul]
    calc 2*H*(1+2*H)*G ≤ 2*H*H^3*G := by gcongr
      _ = 2*H^4*G := by ring
      _ ≤ H^6*G := by
        have hh : 2 ≤ H^2 := by nlinarith only [hH]
        calc 2*H^4*G = 2*(H^4*G) := by ring
          _ ≤ H^2*(H^4*G) := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = H^6*G := by ring
  have hK1 : 1 ≤ H^10*G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH1) hG
  have hdenpos : 0 < H⁻¹^2-H⁻¹^4 :=
    (by positivity : 0 < H⁻¹^3).trans_le (density_lower hH)
  obtain ⟨hinterp,hmass⟩ := interpolation_mass_budgets hH hG hZ hωinv
  obtain ⟨hsnap,hsecond⟩ := row_error_bounds hH hG hZ he.le
  have hmove : 2*Z^2*(1+2*(H^6*G))*(δ*(1+2*H)/G⁻¹+ω) ≤ e := by
    calc _ ≤ 2*Z^2*(1+2*(H^6*G))*(ω+ω) := by gcongr
      _ = Z^2*(4*(1+2*(H^6*G)))*ω := by ring
      _ ≤ Z^2*Z*ω := by
        gcongr
        linarith only [h12,hB1]
      _ = Z^3*ω := by ring
      _ ≤ Z^10*ω := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hZ1 (by norm_num)) hω.le
      _ ≤ e := by nlinarith only [(le_div_iff₀ (pow_pos hZ0 10)).mp hωe]
  have hZ24 : Z^2+2 ≤ Z^4 := by nlinarith only [hZ2,sq_nonneg (Z^2-1)]
  have htrans : e+(3*((1+4*H)*e)+16*((1+4*H)*e)*(H^10*G)/Z⁻¹)+
      2*Z^2*(1+2*(H^6*G))*(δ*(1+2*H)/G⁻¹+ω) ≤ Z^4*e := by
    calc _ ≤ e+Z^2*e+e := by gcongr
      _ = (Z^2+2)*e := by ring
      _ ≤ Z^4*e := mul_le_mul_of_nonneg_right hZ24 he.le
  refine {
    H_lower := hH1, delta_pos := hδ, delta_le_one := hδleω.trans hωle1,
    error_pos := he, chart_b_pos := hχb, chart_v_pos := hχv,
    direction_gap_pos := by dsimp [scales]; positivity, grid_mesh_pos := hω,
    anchor_gap_pos := by dsimp [scales]; positivity, box_pos := by dsimp [scales]; positivity,
    interpolation_bound_lower := hK1, beta_bound_lower := by dsimp [scales]; nlinarith only [hZ2],
    far_radius_pos := by dsimp [scales]; positivity, near_direction_nonneg := by dsimp [scales]; positivity,
    near_direction_small := sub_pos.mp hdenpos, near_axis_nonneg := by dsimp [scales]; positivity,
    half_budget := palette_half_budget hH,
    fine_mesh := hδleω, grid_error := hωlee, grid_box := hωle1.trans hB1,
    chart_mesh := by change 4*(2*H)*ω ≤ χb; nlinarith only [hchart],
    velocity_mesh := hvelocity, box_budget := hbox, coefficient_budget := hmodel,
    interpolation_budget := hinterp, mass_pos := by dsimp [scales]; positivity, mass_floor := hmass,
    beta_budget := ?_, constant_budget := hKZ.trans hZsq,
    axes_budget := haxesZ.trans hZsq, actual_error_nonneg := by dsimp [scales]; positivity,
    actual_error_budget := htrans, second_error_budget := ?_ }
  · change 2*(H^10*G)^2/Z⁻¹ ≤ Z^2
    rw [div_inv_eq_mul]
    calc _ = (2*H^20*G^2)*Z := by ring
      _ ≤ Z*Z := mul_le_mul_of_nonneg_right hbeta hZ0.le
      _ = Z^2 := by ring
  · exact hsecond.trans (mul_le_mul_of_nonneg_right (show Z^2 ≤ Z^4 by linarith only [hZ24]) he.le)

end Submission.Lib.K4CommonFieldCore.FieldPower
