import Mathlib
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open Polynomial
/-- A monic integral polynomial with a rootless reduction modulo n has no rational root. -/
theorem no_rat_root_mod (n : ℕ) (p : Polynomial ℤ) (hp : p.Monic)
    (h₂ : ∀ z : ZMod n, aeval z p ≠ 0) (t : ℚ) : aeval t p ≠ 0 := by
  intro h
  obtain ⟨a,rfl,_⟩ := exists_integer_of_is_root_of_monic hp h
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at h
  change (↑(p.eval a) : ℚ) = 0 at h
  have ha : p.eval a = 0 := by exact_mod_cast h
  exact h₂ (algebraMap ℤ (ZMod n) a) (by rw [aeval_algebraMap_apply_eq_algebraMap_eval,ha,_root_.map_zero])
/-- The two factors of the seven-parameter numerator and the factor over j=1728
are monic and have no zero modulo two. -/
theorem seven_regular (t : ℚ) :
    t^2+13*t+49 ≠ 0 ∧ t^2+5*t+1 ≠ 0 ∧ t^4+14*t^3+63*t^2+70*t-7 ≠ 0 := by
  have h1 := no_rat_root_mod 2 ((X : Polynomial ℤ)^2+13*X+49) (by monicity!)
    (by intro z; simp only [map_add,map_ofNat,map_mul,map_pow,aeval_X]; revert z; decide) t
  have h2 := no_rat_root_mod 2 ((X : Polynomial ℤ)^2+5*X+1) (by monicity!)
    (by intro z; simp only [map_add,map_one,map_ofNat,map_mul,map_pow,aeval_X]; revert z; decide) t
  have h3 := no_rat_root_mod 2 ((X : Polynomial ℤ)^4+14*X^3+63*X^2+70*X-7) (by monicity!)
    (by intro z; simp only [map_sub,map_add,map_ofNat,map_mul,map_pow,aeval_X]; revert z; decide) t
  simp only [map_sub,map_add,map_ofNat,map_one,map_mul,map_pow,aeval_X] at h1 h2 h3
  exact ⟨h1,h2,h3⟩
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
