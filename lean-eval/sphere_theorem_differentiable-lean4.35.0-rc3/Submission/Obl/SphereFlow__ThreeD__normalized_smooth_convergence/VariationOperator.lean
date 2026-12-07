import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ConnectionTensors
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciVariation
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CurvatureTensorOperations

/-! The connection variation is a parallel contraction of the Ricci gradient. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type u} [Fintype ι]

theorem bundleD_three (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (U : (ι × (ι × ι)) → R) (m i j k : ι) :
    bundleD d (prolongedConnection (covTwoConnection Γ) Γ) m U (i,(j,k)) =
      covDerivativeThree d Γ (fun i j k => U (i,(j,k))) m i j k := by
  rw [show U = Function.uncurry (fun i p => U (i,p)) from rfl, bundleD_prolonged]
  simp only [bundleD1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun p => U (i,p)) = Function.uncurry (fun j k => U (i,(j,k))) from rfl,
    covTwo_derivative]
  simp only [covDerivativeThree, Function.uncurry]
  ring

theorem bundleD_variation_type (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (U : (ι × (ι × ι)) → R) (m i a j : ι) :
    bundleD d (prolongedConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ)
      m U (i,(a,j)) =
      connectionTensorDerivative d Γ (fun a i j => U (i,(a,j))) m a i j := by
  rw [show U = Function.uncurry (fun i p => U (i,p)) from rfl, bundleD_prolonged]
  simp only [bundleD1, bundleD_endomorphism, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    endomorphismD, connectionTensorDerivative, sum_sub_distrib, Function.uncurry, mul_comm (U _)]
  ring

open Classical in
noncomputable def variationCombinationCoeff (p q : ι × (ι × ι)) : R :=
  -(if q = p then 1 else 0) - (if q = (p.2.1,(p.1,p.2.2)) then 1 else 0) +
    (if q = (p.2.2,(p.1,p.2.1)) then 1 else 0)

theorem variationCombinationCoeff_apply (U : (ι × (ι × ι)) → R) (i j k : ι) :
    arrayLinear (variationCombinationCoeff (R := R)) U (i,(j,k)) =
      -(U (i,(j,k)) + U (j,(i,k)) - U (k,(i,j))) := by
  classical
  simp only [arrayLinear, variationCombinationCoeff, add_mul, sub_mul, neg_mul,
    ite_mul, one_mul, zero_mul, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
    sum_ite_eq', mem_univ, ite_true]
  ring

theorem variationCombinationCoeff_parallel
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (prolongedConnection (covTwoConnection Γ) Γ)
      (prolongedConnection (covTwoConnection Γ) Γ) (variationCombinationCoeff (R := R)) := by
  intro m U
  have he : arrayLinear (variationCombinationCoeff (R := R)) U =
      (fun p => -(U p + U (p.2.1,(p.1,p.2.2)) - U (p.2.2,(p.1,p.2.1)))) := by
    funext ⟨i,j,k⟩
    exact variationCombinationCoeff_apply U i j k
  funext ⟨i,j,k⟩
  rw [he, bundleD_three, variationCombinationCoeff_apply]
  simp only [bundleD_three]
  exact covDerivativeThree_variation_combination d Γ (fun i j k => U (i,(j,k))) m i j k

noncomputable def variationCombinationOperation (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (good : (R →ₐ[ℝ] ℝ) → Prop) :
    BoundedParallelLinear d (prolongedConnection (covTwoConnection Γ) Γ)
      (prolongedConnection (covTwoConnection Γ) Γ) good where
  coeff := variationCombinationCoeff
  parallel := variationCombinationCoeff_parallel d Γ
  bound := 3
  bound_nonneg := by norm_num
  coeff_bound φ hφ p q := by
    classical
    simp only [variationCombinationCoeff]
    split_ifs <;> norm_num [map_ofNat]

open Classical in
noncomputable def raiseVariationCoeff (P : ι → ι → R) (p q : ι × (ι × ι)) : R :=
  if p.1 = q.1 ∧ p.2.2 = q.2.1 then P p.2.1 q.2.2 else 0

theorem raiseVariationCoeff_apply (P : ι → ι → R) (U : (ι × (ι × ι)) → R) (i a j : ι) :
    arrayLinear (raiseVariationCoeff P) U (i,(a,j)) = ∑ l, P a l * U (i,(j,l)) := by
  classical
  simp only [arrayLinear, raiseVariationCoeff, Fintype.sum_prod_type, ite_mul, zero_mul,
    ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]

theorem raiseVariationCoeff_parallel (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k)) :
    IsParallelLinear d (prolongedConnection (covTwoConnection Γ) Γ)
      (prolongedConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ)
      (raiseVariationCoeff P) := by
  intro m U
  have he : arrayLinear (raiseVariationCoeff P) U = (fun p => ∑ l, P p.2.1 l * U (p.1,(p.2.2,l))) := by
    funext ⟨i,a,j⟩
    exact raiseVariationCoeff_apply P U i a j
  funext ⟨i,a,j⟩
  rw [he, bundleD_variation_type, raiseVariationCoeff_apply]
  simp only [bundleD_three]
  exact connectionTensorDerivative_raise d Γ P hP (fun i j k => U (i,(j,k))) m a i j

noncomputable def raiseVariationOperation (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    BoundedParallelLinear d (prolongedConnection (covTwoConnection Γ) Γ)
      (prolongedConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ) good where
  coeff := raiseVariationCoeff P
  parallel := raiseVariationCoeff_parallel d Γ P hP
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ p q := by
    classical
    simp only [raiseVariationCoeff]
    split_ifs
    · exact hP0 φ hφ p.2.1 q.2.2
    · simp

noncomputable def connectionVariationOperation (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :=
  (raiseVariationOperation d Γ P hP good hP0).comp (variationCombinationOperation d Γ good)

theorem connectionVariationOperation_apply (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)
    (U : (ι × (ι × ι)) → R) (i a j : ι) :
    arrayLinear (connectionVariationOperation d Γ P hP good hP0).coeff U (i,(a,j)) =
      -∑ l, P a l * (U (i,(j,l)) + U (j,(i,l)) - U (l,(i,j))) := by
  dsimp only [connectionVariationOperation, BoundedParallelLinear.comp,
    raiseVariationOperation, variationCombinationOperation]
  rw [arrayLinear_comp, raiseVariationCoeff_apply]
  simp only [variationCombinationCoeff_apply, mul_neg, sum_neg_distrib]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
