import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantReaction

/-!
# Ricci variation in covariant form

We first differentiate the curvature trace, then replace the connection
variation by the covariant metric variation formula.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type*} [Fintype ι]

/-- Covariant derivative of a tensor with three covariant indices. -/
def covDerivativeThree (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : ι → ι → ι → R) (m i j k : ι) : R :=
  d m (C i j k) - (∑ a, Γ a m i * C a j k) -
    (∑ a, Γ a m j * C i a k) - ∑ a, Γ a m k * C i j a

/-- Hessian of a covariant two-tensor. -/
def covHessianTwo (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (A : ι → ι → R) (m n i j : ι) : R :=
  covDerivativeThree d Γ (covDerivativeTwo d Γ A) m n i j

/-- Covariant derivative of a tensor with one upper and two lower indices. -/
def connectionTensorDerivative (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (V : ι → ι → ι → R) (m k i j : ι) : R :=
  d m (V k i j) + (∑ a, Γ k m a * V a i j) -
    (∑ a, Γ a m i * V k a j) - ∑ a, Γ a m j * V k i a

/-- The Palatini formula, obtained by differentiating the curvature trace. -/
theorem ricci_variation_palatini
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (Γ : ι → ι → ι → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (Rc : ι → ι → R)
    (hRc : ∀ j k, Rc j k = ∑ i, baseCurvature d Γ i i j k) (j k : ι) :
    dt (Rc j k) =
      (∑ i, connectionTensorDerivative d Γ (fun k i j => dt (Γ k i j)) i i j k) -
        ∑ i, connectionTensorDerivative d Γ (fun k i j => dt (Γ k i j)) j i i k := by
  rw [hRc, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [baseCurvature, bundleCurvature, map_add, map_sub, map_sum, hdt,
    Derivation.leibniz, smul_eq_mul, connectionTensorDerivative, sum_add_distrib,
    sum_sub_distrib]
  have hcancel : ∑ a, Γ a i j * dt (Γ i a k) = ∑ a, Γ a j i * dt (Γ i a k) :=
    sum_congr rfl fun a _ => by rw [hΓ a i j]
  have h1 : ∑ a, dt (Γ i i a) * Γ a j k = ∑ a, Γ a j k * dt (Γ i i a) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∑ a, dt (Γ i j a) * Γ a i k = ∑ a, Γ a i k * dt (Γ i j a) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp only [mul_comm (dt _)] at h1 h2 ⊢
  rw [hcancel]
  ring

/-- Raising an index with a parallel inverse metric commutes with the
covariant derivative. -/
theorem connectionTensorDerivative_raise
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (C : ι → ι → ι → R) (m k i j : ι) :
    connectionTensorDerivative d Γ (fun k i j => ∑ l, P k l * C i j l) m k i j =
      ∑ l, P k l * covDerivativeThree d Γ C m i j l := by
  have h1 : ∑ a, ∑ l, Γ k m a * (P a l * C i j l) =
      ∑ l, ∑ a, P a l * Γ k m a * C i j l := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∑ l, ∑ a, P k a * Γ l m a * C i j l =
      ∑ l, ∑ a, P k l * Γ a m l * C i j a := sum_comm
  have h3 : ∑ a, ∑ l, Γ a m i * (P k l * C a j l) =
      ∑ l, ∑ a, P k l * (Γ a m i * C a j l) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h4 : ∑ a, ∑ l, Γ a m j * (P k l * C i a l) =
      ∑ l, ∑ a, P k l * (Γ a m j * C i a l) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [connectionTensorDerivative, covDerivativeThree, map_sum, Derivation.leibniz,
    smul_eq_mul, hP, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    mul_sum, sum_mul, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [h1, h3, h4]
  simp only [mul_assoc, mul_left_comm, mul_comm] at h2 ⊢
  linear_combination -h2

/-- Differentiation commutes with the three-index permutation used in the
connection variation formula. -/
theorem covDerivativeThree_variation_combination
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (C : ι → ι → ι → R)
    (m i j k : ι) :
    covDerivativeThree d Γ (fun i j k => -(C i j k + C j i k - C k i j)) m i j k =
      -(covDerivativeThree d Γ C m i j k + covDerivativeThree d Γ C m j i k -
        covDerivativeThree d Γ C m k i j) := by
  simp only [covDerivativeThree, map_neg, map_add, map_sub, mul_neg, mul_add,
    mul_sub, sum_neg_distrib, sum_add_distrib, sum_sub_distrib]
  ring

theorem ricci_variation_hessian [DecidableEq ι]
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : ι → ι → R) (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : ι → ι → ι → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (hRc : ∀ j k, Rc j k = ∑ i, baseCurvature d Γ i i j k) (j k : ι) :
    dt (Rc j k) =
      -(∑ i, ∑ l, P i l * (covHessianTwo d Γ Rc i j k l +
        covHessianTwo d Γ Rc i k j l - covHessianTwo d Γ Rc i l j k)) +
      ∑ i, ∑ l, P i l * (covHessianTwo d Γ Rc j i k l +
        covHessianTwo d Γ Rc j k i l - covHessianTwo d Γ Rc j l i k) := by
  have hV : (fun k i j => dt (Γ k i j)) =
      (fun k i j => ∑ l, P k l *
        (-(covDerivativeTwo d Γ Rc i j l + covDerivativeTwo d Γ Rc j i l -
          covDerivativeTwo d Γ Rc l i j))) := by
    funext k i j
    simpa only [mul_neg, sum_neg_distrib] using
      connection_variation d dt hdt g P Rc hg hPg Γ hΓ hmet hflow k i j
  rw [ricci_variation_palatini d dt hdt Γ hΓ Rc hRc, hV]
  simp only [connectionTensorDerivative_raise d Γ P hP
    (fun i j l => -(covDerivativeTwo d Γ Rc i j l + covDerivativeTwo d Γ Rc j i l -
      covDerivativeTwo d Γ Rc l i j)), covDerivativeThree_variation_combination]
  simp only [covHessianTwo, mul_neg, sum_neg_distrib]
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
