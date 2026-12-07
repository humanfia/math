import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelLinear
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantCurvature

/-! The connection on endomorphisms and its parallel action on sections. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

open Classical in
noncomputable def endomorphismConnection (A : ι → κ → κ → R)
    (i : ι) (p q : κ × κ) : R :=
  (if p.2 = q.2 then A i p.1 q.1 else 0) - (if p.1 = q.1 then A i q.2 p.2 else 0)

theorem bundleD_endomorphism
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (M : (κ × κ) → R) (i : ι) (a b : κ) :
    bundleD d (endomorphismConnection A) i M (a,b) =
      endomorphismD d A i (fun a b => M (a,b)) a b := by
  classical
  simp only [bundleD, endomorphismConnection, endomorphismD, Fintype.sum_prod_type,
    sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, sum_ite_irrel,
    sum_const_zero, mem_univ, ite_true]
  simp only [sum_sub_distrib, mul_comm (M _)]

theorem bundleD_endomorphism_apply
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (M : κ → κ → R) (u : κ → R) (i : ι) (a : κ) :
    bundleD d A i (fun a => ∑ b, M a b * u b) a =
      (∑ b, endomorphismD d A i M a b * u b) +
        ∑ b, M a b * bundleD d A i u b := by
  have hs : (∑ b, ∑ c, M a c * A i c b * u b) = ∑ b, ∑ c, M a b * A i b c * u c :=
    sum_comm
  have ht : (∑ c, ∑ b, A i a c * (M c b * u b)) =
      ∑ b, ∑ c, A i a c * M c b * u b := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [bundleD, endomorphismD, map_sum, Derivation.leibniz, smul_eq_mul,
    mul_sum, sum_mul, mul_add, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  simp only [mul_assoc, mul_left_comm, mul_comm] at hs ht ⊢
  linear_combination hs + ht

open Classical in
noncomputable def endomorphismApplyCoeff (a : κ) (p : κ × κ) (b : κ) : R :=
  if a = p.1 then if p.2 = b then 1 else 0 else 0

theorem endomorphismApplyCoeff_apply (M : (κ × κ) → R) (u : κ → R) (a : κ) :
    arrayBilinear (endomorphismApplyCoeff (R := R)) M u a = ∑ b, M (a,b) * u b := by
  classical
  simp only [arrayBilinear, endomorphismApplyCoeff, Fintype.sum_prod_type, ite_mul,
    zero_mul, one_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]

theorem endomorphismApplyCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) :
    IsParallelBilinear d (endomorphismConnection A) A A (endomorphismApplyCoeff (R := R)) := by
  intro i M u
  have he : arrayBilinear (endomorphismApplyCoeff (R := R)) M u =
      (fun a => ∑ b, M (a,b) * u b) := by
    funext a
    exact endomorphismApplyCoeff_apply M u a
  funext a
  rw [he, bundleD_endomorphism_apply]
  simp only [Pi.add_apply, endomorphismApplyCoeff_apply, bundleD_endomorphism]

noncomputable def endomorphismApplyOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop) :
    BoundedParallelBilinear d (endomorphismConnection A) A A good where
  coeff := endomorphismApplyCoeff
  parallel := endomorphismApplyCoeff_parallel d A
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ a p b := by
    classical
    simp only [endomorphismApplyCoeff]
    split_ifs <;> simp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
