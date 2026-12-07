import Submission.Obl.Mazur__no_stable_cyclic_subgroup.RationalRoot
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
namespace SevenCollision
open Polynomial
private def J (t : ℚ) := (t^2+13*t+49)*(t^2+5*t+1)^3
private def g (t : ℚ) := t^4+14*t^3+63*t^2+70*t-7
private theorem regular (t : ℚ) : g t ≠ 0 := (seven_regular t).2.2
private theorem discr (s : ℚ) : J s - 1728*s = (g s)^2 := by unfold J g; ring
theorem point {s t : ℚ} (hne : s ≠ t)
    (he : (s^2+13*s+49)*(s^2+5*s+1)^3*t = (t^2+13*t+49)*(t^2+5*t+1)^3*s) :
    ∃ X Y : ℚ, X ≠ 0 ∧ Y^2 = X^3+21*X^2+112*X := by
  change J s*t = J t*s at he
  obtain ⟨q, hq⟩ : ∃ q : ℚ, g s = q*g t := ⟨g s/g t, (div_mul_cancel₀ (g s) (regular t)).symm⟩
  have hst : s = q^2*t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (regular t))
    have h : g s ^ 2 * t = g t ^ 2 * s := by linear_combination he - t*discr s + s*discr t
    rw [hq] at h
    linear_combination -h
  have hq1 : q ≠ 1 := fun h => hne (by rw [hst,h]; ring)
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = s+t := ⟨s+t, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℚ, v = q*t := ⟨q*t, rfl⟩
  have huv : u^2-4*v^2 = (s-t)^2 := by rw [hu, hv]; linear_combination 4*t*hst
  have hF : v*u^3+v*(v+14)*u^2+v*(-2*v^2+14*v+63)*u-v^4-14*v^3+63*v^2+70*v+7 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hq1)
    have hgg : g (q^2*t) = q*g t := hst ▸ hq
    unfold g at hgg
    rw [hu, hv, hst]
    linear_combination hgg
  have hv1 : v ≠ 1 := by
    intro hv1
    have huc : (u+5)^3 = 0 := by rw [hv1] at hF; linear_combination hF
    have hu5 : u+5 = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp huc
    have hs21 : IsSquare (21 : ℚ) := ⟨s-t, by rw [← sq,← huv,hv1,show u = -5 by linarith]; norm_num⟩
    exact (by norm_num : ¬ IsSquare (21 : ℚ)) hs21
  obtain ⟨z, hz_def⟩ : ∃ z : ℚ, z = (u+5)/(v-1) := ⟨(u+5)/(v-1), rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℚ, k = z^3+z^2-2*z-1 := ⟨z^3+z^2-2*z-1, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℚ, L = z^2+3*z-3 := ⟨z^2+3*z-3, rfl⟩
  have huz : u = z*(v-1)-5 := by rw [hz_def]; field_simp [sub_ne_zero.mpr hv1]; ring
  have hk : k*v = 7 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr hv1))
    rw [huz] at hF
    rw [hk_def]
    linear_combination hF
  have hminus : k*(u-2*v) = -L^2 := by
    rw [huz, hL_def]; rw [hk_def] at hk ⊢
    linear_combination (z-2)*hk
  have hplus : k*(u+2*v) = 28-L^2 := by linear_combination hminus + 4*hk
  have hk₀ : k ≠ 0 := by intro h; norm_num [h] at hk
  have hL : L ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),neg_zero] at hminus
    have e := sub_eq_zero.mp ((mul_eq_zero.mp hminus).resolve_left hk₀)
    rw [e] at huv
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination -huv)))
  obtain ⟨w, hw_def⟩ : ∃ w : ℚ, w = k*(s-t)/L := ⟨k*(s-t)/L, rfl⟩
  have hw : w^2 = L^2-28 := by
    rw [hw_def, div_pow, div_eq_iff (pow_ne_zero 2 hL),mul_pow,← huv,
      show k^2*(u^2-4*v^2) = (k*(u-2*v))*(k*(u+2*v)) by ring,hminus,hplus]
    ring
  obtain ⟨X, hX_def⟩ : ∃ X : ℚ, X = 2*(L+w) := ⟨2*(L+w), rfl⟩
  have hX : X ≠ 0 := by intro h; rw [hX_def] at h; rw [show w = -L by linarith,neg_sq] at hw; linarith
  refine ⟨X,X*(2*z+3),hX,?_⟩
  have hz : (2*z+3)^2 = 4*L+21 := by rw [hL_def]; ring
  rw [mul_pow,hz,hX_def]
  linear_combination -8*(L+w)*hw
end SevenCollision
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
