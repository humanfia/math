import Submission.P2M.Context_5380339ad63d4eb29cc2defd765eb7da
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
                                                      
                               
                                       
                              
                               

open Geometry.Equichordal

private lemma isotropic_sign_sq (s : Bool) : isotropicSign s ^ 2 = -1 := by
  cases s <;> simp [isotropicSign, Complex.I_sq]

theorem _root_.P2M_Sol_acd05a2c76e946d89380e2defd0b7ee0.solution (b : ℂ) (p q : Fin 3 → ℂ)
    (hp : p 2 ≠ 0) (hq : q ≠ 0) (hq2 : q 2 = 0) :
    CartesianHomogeneousEquationsOn b p q ↔
      ∃ s : Bool, q 0 ≠ 0 ∧ q 1 = isotropicSign s * q 0 ∧
        p 1 = isotropicSign s * (p 0 - b * p 2) := by
  constructor
  · rintro ⟨hc, hx⟩
    dsimp [cartesianCircleForm] at hc
    dsimp [cartesianCrossForm] at hx
    rw [hq2] at hc hx
    have hiso : q 0 ^ 2 + q 1 ^ 2 = 0 := by
      apply (mul_eq_zero.mp (show p 2 ^ 2 * (q 0 ^ 2 + q 1 ^ 2) = 0 by
        linear_combination hc)).resolve_left (pow_ne_zero 2 hp)
    have hq0 : q 0 ≠ 0 := by
      intro hz
      have hy : q 1 = 0 := sq_eq_zero_iff.mp (by simpa [hz] using hiso)
      apply hq
      funext i
      fin_cases i <;> simp [hz, hy, hq2]
    have hsquare : q 1 ^ 2 = (Complex.I * q 0) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      linear_combination hiso
    have hsign : ∃ s : Bool, q 1 = isotropicSign s * q 0 := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsquare with h | h
      · exact ⟨true, by simpa [isotropicSign] using h⟩
      · exact ⟨false, by simpa [isotropicSign] using h⟩
    obtain ⟨s, hs⟩ := hsign
    refine ⟨s, hq0, hs, ?_⟩
    apply (mul_right_cancel₀ hq0)
    rw [hs] at hx
    linear_combination -hx
  · rintro ⟨s, _, hy, hp1⟩
    constructor
    · dsimp [cartesianCircleForm]
      rw [hq2, hy]
      ring_nf
      rw [isotropic_sign_sq]
      ring
    · dsimp [cartesianCrossForm]
      rw [hq2, hy, hp1]
      ring

