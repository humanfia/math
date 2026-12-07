import Submission.Obl.Mazur__exclude_genus_two_orders.TateRecurrence
import Submission.Obl.Mazur__exclude_genus_two_orders.HyperellipticModels
import Submission.Obl.Mazur__x1_13_rational_abscissas
import Submission.Obl.Mazur__exclude_genus_two_orders.Sixteen
import Submission.Obl.Mazur__x1_18_rational_abscissas
namespace Submission.Obl.Mazur__exclude_genus_two_orders
/-- Parametrize the entries for 3P through 7P by `u` and `w = b/x(7P)`. -/
private theorem first_entries {r s a d w : ℚ} (hr : r-1 ≠ 0) (hs : s ≠ 0)
    (ha : a ≠ 0) (ht : a-1 ≠ 0) (h₃ : r-1 = a*(s-1))
    (h₄ : r*(s-1) = d*(a-1)) (h₅ : s*(a-1) = w*(d-1)) :
    ∃ u : ℚ, u ≠ 0 ∧ u+1 ≠ 0 ∧ a = 1+u*w ∧
      r = 1+u*(u+1)*w ∧ a*d = r*(u+1) := by
  let v := (r-1)/(a-1)
  have hv : v ≠ 0 := div_ne_zero hr ht
  have hvr : v*(a-1) = r-1 := div_mul_cancel₀ _ ht
  have had : a*d = r*v := by
    apply mul_right_cancel₀ ht
    linear_combination -a*h₄ - r*h₃ - r*hvr
  have has : a*s = a+v*(a-1) := by linear_combination -h₃ - hvr
  have hd : d-1 = (v-1)*s := by
    apply mul_left_cancel₀ ha
    linear_combination had - v*hvr - (v-1)*has
  have hw : a-1 = (v-1)*w := by
    apply mul_left_cancel₀ hs
    linear_combination h₅ + w*hd
  refine ⟨v-1, ?_, by simpa using hv, ?_, ?_, by simpa using had⟩
  · intro he
    rw [he, zero_mul] at hw
    exact ht hw
  · linear_combination hw
  · linear_combination -hvr + v*hw
private theorem exclude_sequence {N : ℕ} (S : ReciprocalSequence N)
    (hN : N = 13 ∨ N = 16 ∨ N = 18) : False := by
  have hbound : 13 ≤ N := by omega
  let r := S.f 1
  let s := S.f 2
  let a := S.f 3
  let d := S.f 4
  let w := S.f 5
  let l := S.f 6
  let m := S.f 7
  have h₃ : r-1 = a*(s-1) := by
    simpa only [S.start, one_mul] using S.step 0 (by omega)
  obtain ⟨u,hu,hv,ha,hr,had⟩ := first_entries (r := r) (s := s) (a := a) (d := d) (w := w)
    (S.sub_one_ne 0 (by omega))
    (S.nonzero 2 (by omega)) (S.nonzero 3 (by omega)) (S.sub_one_ne 2 (by omega))
    h₃ (S.step 1 (by omega)) (S.step 2 (by omega))
  have hw : w ≠ 0 := S.nonzero 5 (by omega)
  let A := 1+u*(u+2)*w
  have hl : l*(w-1) = u*A := calc
    l*(w-1) = a*(d-1) := (S.step 3 (by omega)).symm
    _ = r*(u+1)-a := by linear_combination had
    _ = u*A := by rw [hr, ha]; dsimp only [A]; ring
  have hl' : (l-1)*(w-1) = (u+1)*(r-w) := by
    rw [hr]
    dsimp only [A] at hl
    linear_combination hl
  have h₇ : d*(w-1) = m*(l-1) := S.step 4 (by omega)
  have hm : a*m*(r-w) = r*(w-1)^2 := by
    apply mul_right_cancel₀ hv
    linear_combination -a*m*hl' - a*(w-1)*h₇ + (w-1)^2*had
  rcases hN with hN | hN | hN
  · have he : d = w := S.reflect 4 5 (by omega)
    rw [he, hr, ha] at had
    have eqn : (u+1)*((u+1)-1)*(1+(u+1)*(u*w)) = (u*w)*(1+u*w) := by
      linear_combination -u*had
    obtain ⟨x,y,hy,h₀,h₁⟩ := point_on_13 hv (by simpa using hu) eqn
    exact (Mazur.x1_13_rational_abscissas x y hy).elim h₀ h₁
  · have he : m = w := S.reflect 7 5 (by omega)
    rw [he, ha, hr] at hm
    obtain ⟨x,y,hy,h₀,h₁,h₂⟩ := point_on_16 hu hv hw hm
    rcases level16_rational_points x y hy with hx | hx | hx
    · exact h₀ hx
    · exact h₁ hx
    · exact h₂ hx
  · have he : S.f 8 = l := S.reflect 8 6 (by omega)
    have h₈ : w*(l-1) = S.f 8*(m-1) := S.step 5 (by omega)
    rw [he] at h₈
    have hmul : w*(u+1)*(r-w) = u*A*(m-1) := by
      linear_combination -w*hl' + (w-1)*h₈ + (m-1)*hl
    have hfac : r*(w-1)^2-a*(r-w) = w*(u+1)*(w*a-A) := by
      rw [hr, ha]
      dsimp only [A]
      ring
    have eqn : a*(r-w)^2 = u*A*(w*a-A) := by
      apply mul_left_cancel₀ (mul_ne_zero hw hv)
      linear_combination a*(r-w)*hmul + (u*A)*hm + (u*A)*hfac
    rw [ha, hr] at eqn
    obtain ⟨x,y,hy,h₀,h₁⟩ := point_on_18 hu hv hw eqn
    exact (Mazur.x1_18_rational_abscissas x y hy).elim h₀ h₁
end Submission.Obl.Mazur__exclude_genus_two_orders
theorem Submission.Mazur.exclude_genus_two_orders : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : WeierstrassCurve.Affine.Point E), addOrderOf P ∉ ({13, 16, 18} : Finset ℕ) := by
  intro E _ P h
  have hN : addOrderOf P = 13 ∨ addOrderOf P = 16 ∨ addOrderOf P = 18 := by simpa using h
  obtain ⟨S⟩ := Obl.Mazur__exclude_genus_two_orders.exists_reciprocal_sequence E P rfl (by omega)
  exact Obl.Mazur__exclude_genus_two_orders.exclude_sequence S hN
