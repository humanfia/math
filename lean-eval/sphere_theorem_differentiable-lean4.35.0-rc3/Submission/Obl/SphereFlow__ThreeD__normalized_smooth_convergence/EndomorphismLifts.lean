import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndomorphismOperations

/-! Parallel endomorphism maps associated with prolonging a tensor connection. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

theorem endomorphismD_zero (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (m : ι) :
    endomorphismD d A m (fun _ _ => 0) = (fun _ _ => 0) := by
  funext a b
  simp [endomorphismD]

open Classical in
noncomputable def endomorphismOldCoeff (p : (ι × κ) × (ι × κ)) (q : κ × κ) : R :=
  if p.1.1 = p.2.1 then if q = (p.1.2,p.2.2) then 1 else 0 else 0

open Classical in
noncomputable def endomorphismBaseCoeff (p : (ι × κ) × (ι × κ)) (q : ι × ι) : R :=
  if p.1.2 = p.2.2 then if q = (p.2.1,p.1.1) then -1 else 0 else 0

theorem endomorphismOldCoeff_apply (M : (κ × κ) → R) (p q : ι × κ) :
    arrayLinear (endomorphismOldCoeff (R := R) (ι := ι) (κ := κ)) M (p,q) =
      liftEndomorphism (fun a b => M (a,b)) (fun _ _ => 0) p q := by
  classical
  simp only [arrayLinear, endomorphismOldCoeff, ite_mul, zero_mul, one_mul,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true,
    liftEndomorphism, ite_self, sub_zero]

theorem endomorphismBaseCoeff_apply (M : (ι × ι) → R) (p q : ι × κ) :
    arrayLinear (endomorphismBaseCoeff (R := R) (ι := ι) (κ := κ)) M (p,q) =
      liftEndomorphism (fun _ _ => 0) (fun a b => M (a,b)) p q := by
  classical
  simp only [arrayLinear, endomorphismBaseCoeff, ite_mul, zero_mul, neg_one_mul,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true,
    liftEndomorphism, ite_self, zero_sub]
  split_ifs <;> simp

theorem endomorphismOldCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (endomorphismConnection A)
      (endomorphismConnection (prolongedConnection A Γ)) (endomorphismOldCoeff (R := R) (ι := ι) (κ := κ)) := by
  intro m M
  have he : arrayLinear (endomorphismOldCoeff (R := R) (ι := ι) (κ := κ)) M =
      Function.uncurry (liftEndomorphism (fun a b => M (a,b)) (fun _ _ => 0)) := by
    funext ⟨p,q⟩
    exact endomorphismOldCoeff_apply M p q
  funext ⟨p,q⟩
  rw [he, bundleD_endomorphism]
  change endomorphismD d (prolongedConnection A Γ) m
    (liftEndomorphism (fun a b => M (a,b)) (fun _ _ => 0)) p q = _
  rw [endomorphismD_lift, endomorphismD_zero, endomorphismOldCoeff_apply]
  simp only [bundleD_endomorphism]

theorem endomorphismBaseCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (endomorphismConnection (fun i a b => Γ a i b))
      (endomorphismConnection (prolongedConnection A Γ)) (endomorphismBaseCoeff (R := R) (ι := ι) (κ := κ)) := by
  intro m M
  have he : arrayLinear (endomorphismBaseCoeff (R := R) (ι := ι) (κ := κ)) M =
      Function.uncurry (liftEndomorphism (fun _ _ => 0) (fun a b => M (a,b))) := by
    funext ⟨p,q⟩
    exact endomorphismBaseCoeff_apply M p q
  funext ⟨p,q⟩
  rw [he, bundleD_endomorphism]
  change endomorphismD d (prolongedConnection A Γ) m
    (liftEndomorphism (fun _ _ => 0) (fun a b => M (a,b))) p q = _
  rw [endomorphismD_lift, endomorphismD_zero, endomorphismBaseCoeff_apply]
  simp only [bundleD_endomorphism]

noncomputable def endomorphismOldOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop) :
    BoundedParallelLinear d (endomorphismConnection A)
      (endomorphismConnection (prolongedConnection A Γ)) good where
  coeff := endomorphismOldCoeff
  parallel := endomorphismOldCoeff_parallel d A Γ
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ p q := by
    classical
    simp only [endomorphismOldCoeff]
    split_ifs <;> simp

noncomputable def endomorphismBaseOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop) :
    BoundedParallelLinear d (endomorphismConnection (fun i a b => Γ a i b))
      (endomorphismConnection (prolongedConnection A Γ)) good where
  coeff := endomorphismBaseCoeff
  parallel := endomorphismBaseCoeff_parallel d A Γ
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ p q := by
    classical
    simp only [endomorphismBaseCoeff]
    split_ifs <;> simp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
