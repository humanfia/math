import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetLinearity
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndomorphismOperations
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorContractions
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantFour

/-! Parallel symmetries, trace, and lowering for the curvature tensor. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

open Classical in
noncomputable def permutationCoeff (f : κ → κ) (a b : κ) : R :=
  if b = f a then 1 else 0

theorem permutationCoeff_apply (f : κ → κ) (u : κ → R) (a : κ) :
    arrayLinear (permutationCoeff (R := R) f) u a = u (f a) := by
  classical
  simp [arrayLinear, permutationCoeff]

noncomputable abbrev covFourConnection (Γ : ι → ι → ι → R) :=
  prolongedConnection (prolongedConnection (covTwoConnection Γ) Γ) Γ

theorem bundleD_four (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : (ι × (ι × (ι × ι))) → R) (m i j k l : ι) :
    bundleD d (covFourConnection Γ) m C (i,(j,(k,l))) =
      covDerivativeFour d Γ (fun i j k l => C (i,(j,(k,l)))) m i j k l := by
  rw [bundleD_twice_prolonged]
  simp only [bundleD2, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, covDerivativeFour]
  rw [show (fun a => C (i,(j,a))) = Function.uncurry (fun k l => C (i,(j,(k,l)))) from rfl,
    covTwo_derivative]
  ring

def fourSwapFirst (p : ι × (ι × (ι × ι))) := (p.2.1,(p.1,p.2.2))
def fourSwapLast (p : ι × (ι × (ι × ι))) := (p.1,(p.2.1,(p.2.2.2,p.2.2.1)))
def fourSwapPairs (p : ι × (ι × (ι × ι))) := (p.2.2.1,(p.2.2.2,(p.1,p.2.1)))

theorem fourPermutation_parallel
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (f : (ι × (ι × (ι × ι))) → (ι × (ι × (ι × ι))))
    (hf : ∀ (C : (ι × (ι × (ι × ι))) → R) m p,
      covDerivativeFour d Γ (fun i j k l => C (f (i,(j,(k,l))))) m p.1 p.2.1 p.2.2.1 p.2.2.2 =
        covDerivativeFour d Γ (fun i j k l => C (i,(j,(k,l)))) m
          (f p).1 (f p).2.1 (f p).2.2.1 (f p).2.2.2) :
    IsParallelLinear d (covFourConnection Γ) (covFourConnection Γ)
      (permutationCoeff (R := R) f) := by
  intro m C
  have he : arrayLinear (permutationCoeff (R := R) f) C = C ∘ f := by
    funext a
    exact permutationCoeff_apply f C a
  funext ⟨i,j,k,l⟩
  rw [he, bundleD_four, permutationCoeff_apply]
  rw [show f (i,(j,(k,l))) = ((f (i,(j,(k,l)))).1,
    ((f (i,(j,(k,l)))).2.1,((f (i,(j,(k,l)))).2.2.1,(f (i,(j,(k,l)))).2.2.2))) from rfl,
    bundleD_four]
  exact hf C m (i,(j,(k,l)))

theorem fourSwapFirst_parallel (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (covFourConnection Γ) (covFourConnection Γ)
      (permutationCoeff (R := R) fourSwapFirst) := by
  apply fourPermutation_parallel
  intro C m p
  exact covDerivativeFour_first_swap d Γ (fun i j k l => C (i,(j,(k,l)))) m
    p.1 p.2.1 p.2.2.1 p.2.2.2

theorem fourSwapLast_parallel (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (covFourConnection Γ) (covFourConnection Γ)
      (permutationCoeff (R := R) fourSwapLast) := by
  apply fourPermutation_parallel
  intro C m p
  exact covDerivativeFour_last_swap d Γ (fun i j k l => C (i,(j,(k,l)))) m
    p.1 p.2.1 p.2.2.1 p.2.2.2

theorem fourSwapPairs_parallel (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (covFourConnection Γ) (covFourConnection Γ)
      (permutationCoeff (R := R) fourSwapPairs) := by
  apply fourPermutation_parallel
  intro C m p
  exact covDerivativeFour_pair_swap d Γ (fun i j k l => C (i,(j,(k,l)))) m
    p.1 p.2.1 p.2.2.1 p.2.2.2

open Classical in
noncomputable def curvatureTraceCoeff (P : ι → ι → R)
    (a : ι × ι) (p : ι × (ι × (ι × ι))) : R :=
  if a = (p.2.1,p.2.2.1) then P p.1 p.2.2.2 else 0

theorem curvatureTraceCoeff_apply (P : ι → ι → R)
    (C : (ι × (ι × (ι × ι))) → R) (j k : ι) :
    arrayLinear (curvatureTraceCoeff P) C (j,k) = ∑ i, ∑ l, P i l * C (i,(j,(k,l))) := by
  classical
  simp only [arrayLinear, curvatureTraceCoeff, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_mul, zero_mul]
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]

theorem curvatureTraceCoeff_parallel (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k)) :
    IsParallelLinear d (covFourConnection Γ) (covTwoConnection Γ) (curvatureTraceCoeff P) := by
  intro m C
  have he : arrayLinear (curvatureTraceCoeff P) C =
      Function.uncurry (fun j k => ∑ i, ∑ l, P i l * C (i,(j,(k,l)))) := by
    funext ⟨j,k⟩
    exact curvatureTraceCoeff_apply P C j k
  funext ⟨j,k⟩
  rw [he, ← covDerivativeTwo_eq, covDerivativeFour_trace d Γ P hP,
    curvatureTraceCoeff_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
    congrArg (P i l * ·) (bundleD_four d Γ C m i j k l).symm

open Classical in
noncomputable def lowerEndCoeff (g : ι → ι → R) (p q : ι × ι) : R :=
  if p.1 = q.2 then g p.2 q.1 else 0

theorem lowerEndCoeff_apply (g : ι → ι → R) (F : (ι × ι) → R) (i j : ι) :
    arrayLinear (lowerEndCoeff g) F (i,j) = ∑ a, g j a * F (a,i) := by
  classical
  simp only [arrayLinear, lowerEndCoeff, Fintype.sum_prod_type, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]

theorem lowerEndCoeff_parallel (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (g : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j)) :
    IsParallelLinear d (endomorphismConnection (fun m a b => Γ a m b))
      (covTwoConnection Γ) (lowerEndCoeff g) := by
  intro m F
  have he : arrayLinear (lowerEndCoeff g) F =
      Function.uncurry (lowerEndomorphism g (fun a b => F (a,b))) := by
    funext ⟨i,j⟩
    exact lowerEndCoeff_apply g F i j
  funext ⟨i,j⟩
  rw [he, ← covDerivativeTwo_eq, covDerivativeTwo_lower d Γ g hmet, lowerEndCoeff_apply]
  simp only [bundleD_endomorphism]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
