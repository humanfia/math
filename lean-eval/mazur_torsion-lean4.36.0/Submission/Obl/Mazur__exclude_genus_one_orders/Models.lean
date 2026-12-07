import Submission.Obl.Mazur__exclude_genus_one_orders.TateParameters
namespace Submission.Obl.Mazur__exclude_genus_one_orders
theorem model_of_order_fourteen (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (hN : addOrderOf P = 14) :
    ∃ X Y : ℚ, Y^2 = X*(X^2-11*X+32) ∧ X ≠ 0 ∧ X ≠ 4 ∧ X ≠ 8 := by
  obtain ⟨x,z,hx,hz,ht,he⟩ := quartic_of_order_fourteen E P hN
  obtain ⟨a, ha_def⟩ : ∃ a : ℚ, a = z*(z^3+z^2-2*z-1) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℚ, b = 2*z^3+5*z^2-1 := ⟨_, rfl⟩
  change (z*(z^3+z^2-2*z-1))*x^2 + (2*z^3+5*z^2-1)*x + 2*z+1 = 0 at he
  rw [← ha_def, ← hb_def] at he
  have hz' : z+1 ≠ 0 := by
    intro h
    have h' : z = -1 := by linarith
    simp only [ha_def,hb_def,h'] at he ht
    exact ht (by nlinarith [sq_nonneg (x-1)])
  obtain ⟨d, hd_def⟩ : ∃ d : ℚ, d = (2*a*x+b)/(z+1) := ⟨_, rfl⟩
  have hd : d^2 = (2*z^2+z)^2+2*z+1 := by
    rw [hd_def]
    field_simp
    linear_combination (norm := (rw [ha_def,hb_def]; ring)) 4*a*he
  obtain ⟨k, hk_def⟩ : ∃ k : ℚ, k = d+2*z^2+z := ⟨_, rfl⟩
  have hk : 4*k*z^2+2*(k+1)*z+1-k^2 = 0 := by
    rw [hk_def]; linear_combination -hd
  refine ⟨4*(k+1),4*(4*k*z+k+1),?_,?_,?_,?_⟩
  · linear_combination 64*k*hk
  · intro h
    have h' : k = -1 := by linarith
    rw [h'] at hk
    exact hz (by nlinarith)
  · intro h
    have h' : k = 0 := by linarith
    rw [h'] at hk
    have hh : z = -1/2 := by linarith
    simp only [ha_def,hb_def,hh] at he
    exact hx (by nlinarith)
  · intro h
    have h' : k = 1 := by linarith
    rw [h'] at hk
    exact (mul_ne_zero hz hz') (by linear_combination hk/4)
theorem model_of_order_fifteen (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (hN : addOrderOf P = 15) :
    ∃ X Y : ℚ, Y^2 = X*(X^2-7*X+16) ∧ X ≠ 0 ∧ X ≠ 4 := by
  obtain ⟨x,z,hx,hz,ht,he⟩ := quartic_of_order_fifteen E P hN
  obtain ⟨a, ha_def⟩ : ∃ a : ℚ, a = 1+z^3+2*z^2 := ⟨_, rfl⟩
  change x^2-(1+z^3+2*z^2)*x-z = 0 at he
  rw [← ha_def] at he
  have hz' : z+1 ≠ 0 := by
    intro h
    have h' : z = -1 := by linarith
    simp only [ha_def,h'] at he ht
    exact ht (by nlinarith [sq_nonneg (x-1)])
  obtain ⟨d, hd_def⟩ : ∃ d : ℚ, d = (2*x-a)/(z+1) := ⟨_, rfl⟩
  have hd : d^2 = (z^2+z-1)^2+4*z := by
    rw [hd_def]
    field_simp
    linear_combination (norm := (rw [ha_def]; ring)) 4*he
  obtain ⟨k, hk_def⟩ : ∃ k : ℚ, k = d+z^2+z-1 := ⟨_, rfl⟩
  have hk : 2*k*z^2+(2*k+4)*z-(k^2+2*k) = 0 := by
    rw [hk_def]; linear_combination -hd
  refine ⟨2*(k+2),2*(2*k*z+k+2),?_,?_,?_⟩
  · linear_combination 8*k*hk
  · intro h
    have h' : k = -2 := by linarith
    rw [h'] at hk
    exact hz (by nlinarith)
  · intro h
    have h' : k = 0 := by linarith
    rw [h'] at hk
    exact hz (by linarith)
end Submission.Obl.Mazur__exclude_genus_one_orders
