-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/Correction.lean.
import Mathlib
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
theorem correct_two_degrees {A B D : Type*} [CommGroup A] [CommGroup B] [CommGroup D]
    (generic : A →* B) (u v : A →* D) (degree : A →* Multiplicative ℤ) (point : D)
    (e f : A) (m : ℕ) (vertical : generic ((e/f)^m) = 1)
    (ue : u e = point) (ve : v e = 1) (uf : u f = 1) (vf : v f = point)
    (de : degree e = Multiplicative.ofAdd 1) (df : degree f = Multiplicative.ofAdd 1)
    (balanced : ∀ t : A, u t = 1 → v t = 1 → degree t = 1)
    (x : A) (dx : degree x = 1) (a b : ℤ) (ha : u x = point^a) (hb : v x = point^b) :
    a+b = 0 ∧ ∃ y : A, generic y = generic x ^ m ∧ u y = 1 ∧ v y = 1 := by
  let z := x / (e^a * f^b)
  have hu : u z = 1 := by simp [z,ha,ue,uf]
  have hv : v z = 1 := by simp [z,hb,ve,vf]
  have dz := congrArg Multiplicative.toAdd (balanced z hu hv)
  have sum : a+b = 0 := by
    simp [z,dx,de,df] at dz
    omega
  refine ⟨sum,z^m,?_,by rw [map_pow,hu,one_pow],by rw [map_pow,hv,one_pow]⟩
  have eqn : e ^ a * f ^ b = (e/f)^a := by
    rw [show b = -a by omega,zpow_neg,div_zpow,div_eq_mul_inv]
  have vanishes : generic (e^a * f^b) ^ m = 1 := by
    rw [eqn,map_zpow,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,← map_pow,vertical,one_zpow]
  rw [map_pow,show generic z = generic x / generic (e^a * f^b) from map_div ..,div_pow,vanishes,div_one]
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
