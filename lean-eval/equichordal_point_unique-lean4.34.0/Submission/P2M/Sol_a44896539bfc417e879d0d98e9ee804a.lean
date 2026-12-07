import Submission.P2M.Context_a44071599273424f9478509c4339b5df
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Tactic
                                                           
                     

open Geometry.Equichordal

private lemma circleDirection_circle (t : ℂ) (ht : t ≠ 0) :
    (complexCircleDirection t).1 ^ 2 + (complexCircleDirection t).2 ^ 2 = 1 := by
  dsimp [complexCircleDirection]
  field_simp [ht, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma circleDirection_recover (t : ℂ) :
    (complexCircleDirection t).1 + Complex.I * (complexCircleDirection t).2 = t := by
  dsimp [complexCircleDirection]
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem _root_.P2M_Sol_a44896539bfc417e879d0d98e9ee804a.solution (d e : ℂ) :
    d^2 + e^2 = 1 ↔
      ∃! t : ℂˣ, complexCircleDirection (t : ℂ) = (d, e) := by
  constructor
  · intro hc
    have hprod : (d + Complex.I * e) * (d - Complex.I * e) = 1 := by
      calc
        _ = d^2 - Complex.I^2 * e^2 := by ring
        _ = 1 := by rw [Complex.I_sq]; linear_combination hc
    have ht : d + Complex.I * e ≠ 0 := by
      intro h
      rw [h, zero_mul] at hprod
      exact zero_ne_one hprod
    let t : ℂˣ := Units.mk0 (d + Complex.I * e) ht
    have hinv : (d + Complex.I * e)⁻¹ = d - Complex.I * e :=
      (inv_eq_of_mul_eq_one_right hprod)
    have hdir : complexCircleDirection (t : ℂ) = (d, e) := by
      dsimp [complexCircleDirection, t]
      rw [hinv]
      apply Prod.ext <;> dsimp
      · ring
      · field_simp [Complex.I_ne_zero]
        ring
    refine ⟨t, hdir, ?_⟩
    intro s hs
    apply Units.ext
    have hrecover := circleDirection_recover (s : ℂ)
    rw [hs] at hrecover
    exact hrecover.symm
  · rintro ⟨t, ht, _⟩
    have hc := circleDirection_circle (t : ℂ) t.ne_zero
    rw [ht] at hc
    exact hc


