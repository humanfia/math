import Mathlib
namespace Submission.Obl.Mazur__exclude_genus_two_orders
theorem point_on_13 {v t : ℚ} (hv : v ≠ 0) (hu : v-1 ≠ 0)
    (h : v*(v-1)*(1+v*t) = t*(1+t)) :
    ∃ x y : ℚ, y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1 ∧
      x ≠ 0 ∧ x ≠ -1 := by
  obtain ⟨x, hx_def⟩ : ∃ x : ℚ, x = -v := ⟨-v, rfl⟩
  have hq : t^2 + (x^3+x^2+1)*t = x*(x+1) := by
    rw [hx_def]
    linear_combination -h
  refine ⟨x, 2*t+x^3+x^2+1, ?_, hx_def ▸ neg_ne_zero.mpr hv, ?_⟩
  · linear_combination 4 * hq
  · intro hx
    apply hu
    rw [hx_def] at hx
    linarith
theorem point_on_16 {u w : ℚ} (hu : u ≠ 0) (hv : u+1 ≠ 0) (hw : w ≠ 0)
    (h : (1+u*w)*w*(1+u*(u+1)*w-w) = (1+u*(u+1)*w)*(w-1)^2) :
    ∃ x y : ℚ, y^2 = x*(x^2+1)*(1+2*x-x^2) ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
  obtain ⟨v, hv_def⟩ : ∃ v : ℚ, v = u+1 := ⟨u+1, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z : ℚ, z = (1/w-1)/v := ⟨(1/w-1)/v, rfl⟩
  have hq : v^2*z^2 + (z^3-z^2-z-1)*v + 1 = 0 := by
    rw [hz_def, hv_def]
    linear_combination (norm := (field_simp [hw,hv]; ring1)) -(1/((u+1)^2*w^3)) * h
  have hz₀ : z ≠ 0 := by
    intro hz
    rw [hz, hv_def] at hq
    apply hu
    linear_combination -hq
  have hz₂ : z^2 ≠ 1 := by
    intro hz
    have hcube : z^3 = z := by rw [pow_succ, hz, one_mul]
    rw [hcube, hz, hv_def] at hq
    apply pow_ne_zero 2 hu
    linear_combination hq
  have hden : 1+z ≠ 0 := by
    intro hz
    apply hz₂
    rw [show z = -1 by linarith]
    norm_num
  obtain ⟨Y, hY_def⟩ : ∃ Y : ℚ, Y = 2*z^2*v + z^3-z^2-z-1 := ⟨_, rfl⟩
  have hY : Y^2 = (z^2-1)*(z^2+1)*(z^2-2*z-1) := by
    rw [hY_def]
    linear_combination 4*z^2 * hq
  refine ⟨(1-z)/(1+z), 2*Y/(1+z)^3, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := (field_simp [hden]; ring1)) (4/(1+z)^6) * hY
  · intro hx
    have he := (div_eq_iff hden).mp hx
    apply hz₂
    rw [show z = 1 by linarith]
    norm_num
  · intro hx
    have he := (div_eq_iff hden).mp hx
    exact hz₀ (by linarith)
  · intro hx
    have he := (div_eq_iff hden).mp hx
    linarith
theorem point_on_18 {u w : ℚ} (hu : u ≠ 0) (hv : u+1 ≠ 0) (hw : w ≠ 0)
    (h : (1+u*w)*(1+u*(u+1)*w-w)^2 =
      u*(1+u*(u+2)*w)*(w*(1+u*w)-(1+u*(u+2)*w))) :
    ∃ x y : ℚ, y^2 = x^6 + 2*x^5 + 5*x^4 + 10*x^3 + 10*x^2 + 4*x + 1 ∧
      x ≠ 0 ∧ x ≠ -1 := by
  obtain ⟨v, hv_def⟩ : ∃ v : ℚ, v = u+1 := ⟨u+1, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z : ℚ, z = v + (1/w-1)/u := ⟨v + (1/w-1)/u, rfl⟩
  have hq : (z+1)^2*v^2 - (z^3+3*z^2+4*z+1)*v + z*(z^2+z+1) = 0 := by
    rw [hz_def, hv_def]
    linear_combination (norm := (field_simp [hw,hu,hv]; ring1))
      -(1/((u+1)*u^2*w^3)) * h
  refine ⟨z, 2*(z+1)^2*v-(z^3+3*z^2+4*z+1), ?_, ?_, ?_⟩
  · linear_combination 4*(z+1)^2 * hq
  · intro hz
    rw [hz, hv_def] at hq
    apply mul_ne_zero hv hu
    linear_combination hq
  · intro hz
    rw [hz, hv_def] at hq
    apply hu
    linear_combination hq
end Submission.Obl.Mazur__exclude_genus_two_orders
