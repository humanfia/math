import Submission.Obl.k4_profile_adapted_degree_reduction.Defs

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- Time and determinant bands compare the true duration-times-area
Jacobians, without an incoming coefficient-format exponent. -/
theorem native_jacobian_ratio {N g ξ ta tb da db : ℝ}
    (hN : 1 ≤ N) (hta : 0 < ta) (htb : 0 < tb)
    (hξ : 3*ξ ≤ g) (htime : tb/ta ≤ N^(6*g))
    (hda : da*ta^2 ≤ N^ξ) (hdb : N^(-2*ξ) ≤ db*tb^2) :
    ta⁻¹*da ≤ N^(19*g)*(tb⁻¹*db) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have htime3 : tb^3/ta^3 ≤ N^(18*g) := by
    have hh := pow_le_pow_left₀ (div_nonneg htb.le hta.le) htime 3
    rw [div_pow, ← Real.rpow_mul_natCast hN0.le] at hh
    convert hh using 1 <;> congr 1 <;> norm_num <;> ring
  have hda' : da ≤ N^ξ/ta^2 := (le_div_iff₀ (pow_pos hta 2)).mpr hda
  have hdb' : N^(-2*ξ)/tb^3 ≤ tb⁻¹*db := by
    apply (div_le_iff₀ (pow_pos htb 3)).mpr
    calc
      _ ≤ db*tb^2 := hdb
      _ = _ := by field_simp
  calc
    _ ≤ ta⁻¹*(N^ξ/ta^2) := mul_le_mul_of_nonneg_left hda' (by positivity)
    _ = N^ξ*(tb^3/ta^3)/tb^3 := by field_simp
    _ ≤ N^ξ*N^(18*g)/tb^3 := by gcongr
    _ ≤ (N^(19*g)*N^(-2*ξ))/tb^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = N^(19*g)*(N^(-2*ξ)/tb^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdb' (by positivity)

/-- The exact-base counted hidden-bin cap costs a small original slack power. -/
theorem native_cap_slack_budget {N α ξ : ℝ} (hN : 1 ≤ N) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hlarge : 32 ≤ N^α) :
    16*(1+(N^(2*α+ξ))^2) ≤ N^(5*α+2*ξ) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hK : 1 ≤ N^(2*α+ξ) := Real.one_le_rpow hN (by positivity)
  have he : N^α*(N^(2*α+ξ))^2 = N^(5*α+2*ξ) := by
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
    congr 1
    norm_num
    ring
  have hh := mul_le_mul_of_nonneg_right hlarge (sq_nonneg (N^(2*α+ξ)))
  rw [he] at hh
  nlinarith [sq_nonneg (N^(2*α+ξ)-1)]

/-- Original time/profile bands cancel the actual full-prior source scale
against the native marginal cap. Only gain-sized powers remain. -/
theorem native_cap_relative_power {N α g ξ ζ κ₁ S fFine fGrid K JA JB : ℝ}
    (hN : 1 ≤ N) (hα : 0 ≤ α) (hg : 0 < g) (hξ : 0 ≤ ξ)
    (hαg : α ≤ g/100) (hξg : ξ ≤ g/100) (hζ : ζ ≤ S*g)
    (hκ₁ : 0 < κ₁) (hK : 0 < K) (hKcap : K ≤ N^α) (hlarge : 32 ≤ N^α)
    (hJA : 0 ≤ JA) (hJB : 0 ≤ JB) (hJ : JA ≤ N^(19*g)*JB)
    (hf : fFine-fGrid ≤ (5/κ₁+1)*g) :
    N^(-fGrid+ζ)*(16*(1+(N^(2*α+ξ))^2))*JA ≤
      N^((30+10/κ₁+S)*g)*(N^(-6*α)*(N^(-fFine)*JB/K)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hslack := native_cap_slack_budget hN hα hξ hlarge
  have hKi : N^(-α) ≤ K⁻¹ := by
    rw [Real.rpow_neg hN0.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hN0 α) hK).mpr hKcap
  have hexp : (-fGrid+ζ)+(5*α+2*ξ)+19*g ≤ (30+10/κ₁+S)*g-7*α-fFine := by
    have hκi : 0 ≤ κ₁⁻¹ := inv_nonneg.mpr hκ₁.le
    simp only [div_eq_mul_inv] at hf ⊢
    nlinarith [mul_nonneg hκi hg.le]
  calc
    _ ≤ N^(-fGrid+ζ)*N^(5*α+2*ξ)*(N^(19*g)*JB) := by gcongr
    _ = N^((-fGrid+ζ)+(5*α+2*ξ)+19*g)*JB := by
      calc
        _ = (N^(-fGrid+ζ)*N^(5*α+2*ξ)*N^(19*g))*JB := by ring
        _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ N^((30+10/κ₁+S)*g-7*α-fFine)*JB := by gcongr
    _ = (N^((30+10/κ₁+S)*g)*N^(-6*α)*N^(-fFine)*N^(-α))*JB := by
      have he : N^((30+10/κ₁+S)*g)*N^(-6*α)*N^(-fFine)*N^(-α) =
          N^((30+10/κ₁+S)*g-7*α-fFine) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      rw [he]
    _ ≤ (N^((30+10/κ₁+S)*g)*N^(-6*α)*N^(-fFine)*K⁻¹)*JB := by gcongr
    _ = _ := by ring

end Submission.Obl.k4_profile_adapted_degree_reduction
