import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MetricVariation

open Finset
open scoped Matrix
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
namespace TensorConnection

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-- Contract the first and third covariant indices by an inverse metric. -/
def contractTwo (P : Matrix (Fin n) (Fin n) A) (T : Four (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  fun j l => ∑ p, ∑ q, P p q * T p j q l

private theorem swap_first_third {S : Type*} [AddCommMonoid S]
    (f : Fin n → Fin n → Fin n → S) :
    ∑ p, ∑ q, ∑ r, f p q r = ∑ r, ∑ q, ∑ p, f p q r := by
  rw [sum_comm]
  calc
    _ = ∑ q, ∑ r, ∑ p, f p q r := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- Raising and contracting parallel metric indices commutes with covariant differentiation. -/
theorem nablaTwo_contract (δ : Derivation ℝ A A)
    (B P : Matrix (Fin n) (Fin n) A) (T : Four (Fin n) A)
    (hP : bdM δ P = -(B * P + P * Bᵀ)) :
    nablaTwo δ B (contractTwo P T) = contractTwo P (nablaFour δ B T) := by
  have hdP (p q : Fin n) : δ (P p q) = -∑ r, (B p r * P r q + P p r * B q r) := by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) A => N p q) hP
    simpa only [bdM_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, sum_add_distrib] using h
  ext j l
  have h1 : (∑ p, ∑ q, ∑ r, T p j q l * B p r * P r q) =
      ∑ p, ∑ q, ∑ r, P p q * B r p * T r j q l := by
    rw [swap_first_third]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    exact sum_congr rfl fun r _ => by ring
  have h2 : (∑ p, ∑ q, ∑ r, T p j q l * P p r * B q r) =
      ∑ p, ∑ q, ∑ r, P p q * B r q * T p j r l := by
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
  have h3 : (∑ r, ∑ p, ∑ q, B r j * P p q * T p r q l) =
      ∑ p, ∑ q, ∑ r, P p q * B r j * T p r q l := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
  have h4 : (∑ r, ∑ p, ∑ q, B r l * P p q * T p j q r) =
      ∑ p, ∑ q, ∑ r, P p q * B r l * T p j q r := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
  simp only [nablaTwo_apply, contractTwo, nablaFour, map_sum, Derivation.leibniz,
    smul_eq_mul, hdP, mul_neg, mul_add, mul_sub, mul_sum, sum_neg_distrib,
    sum_add_distrib, sum_sub_distrib]
  simp only [mul_left_comm, mul_comm] at h1 h2 h3 h4 ⊢
  linear_combination -h1 - h2 - h3 - h4

/-- The Hessian of the Ricci contraction is the contraction of the curvature Hessian. -/
theorem hessianTwo_contract (d : Fin n → Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (P : Matrix (Fin n) (Fin n) A)
    (T : Four (Fin n) A) (hP : ∀ a, bdM (d a) P = -(B a * P + P * (B a)ᵀ))
    (a b : Fin n) :
    hessianTwo d B (contractTwo P T) a b = contractTwo P (hessianFour d B T a b) := by
  simp only [hessianTwo, nablaThree, nablaTwo_contract _ _ _ _ (hP _)]
  ext j l
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    contractTwo, hessianFour, mul_sub, mul_sum, sum_sub_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring

end TensorConnection
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
