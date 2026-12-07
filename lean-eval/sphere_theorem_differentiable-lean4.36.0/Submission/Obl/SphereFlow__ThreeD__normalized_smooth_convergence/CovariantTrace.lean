import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciVariation

/-!
# Traces and Hessian commutators
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type*} [Fintype ι]

theorem covDerivativeThree_eq_bundleD1 (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (C : ι → ι → ι → R) (m n i j : ι) :
    covDerivativeThree d Γ C m n i j =
      bundleD1 d (covTwoConnection Γ) Γ m (fun n => Function.uncurry (C n)) n (i,j) := by
  simp only [bundleD1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    covTwo_derivative, Function.uncurry, covDerivativeThree]
  ring

theorem covHessianTwo_eq_bundleD1 (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (m n i j : ι) :
    covHessianTwo d Γ A m n i j =
      bundleD1 d (covTwoConnection Γ) Γ m
        (fun n => bundleD d (covTwoConnection Γ) n (Function.uncurry A)) n (i,j) := by
  have hD : (fun n => Function.uncurry (covDerivativeTwo d Γ A n)) =
      (fun n => bundleD d (covTwoConnection Γ) n (Function.uncurry A)) := by
    funext n ⟨i,j⟩
    exact covDerivativeTwo_eq d Γ A n i j
  rw [covHessianTwo, covDerivativeThree_eq_bundleD1, hD]

open Classical in
/-- Covariant Hessian commutation for a two-tensor. -/
theorem covHessianTwo_commutator (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : ι → ι → ι → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (A : ι → ι → R) (m n i j : ι) :
    covHessianTwo d Γ A m n i j - covHessianTwo d Γ A n m i j =
      -(∑ k, baseCurvature d Γ k m n i * A k j) -
        ∑ k, baseCurvature d Γ k m n j * A i k := by
  rw [covHessianTwo_eq_bundleD1, covHessianTwo_eq_bundleD1,
    bundle_hessian_swap d hd (covTwoConnection Γ) Γ hΓ]
  simp only [covTwoConnection, bundleCurvature_prolonged d hd, cotangent_curvature,
    Fintype.sum_prod_type, Function.uncurry, sub_mul, ite_mul, zero_mul,
    sum_sub_distrib, neg_mul]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_ite_irrel, sum_const_zero,
    sum_neg_distrib]
  ring

theorem covHessianTwo_symm (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (hA : ∀ i j, A i j = A j i)
    (m n i j : ι) : covHessianTwo d Γ A m n i j = covHessianTwo d Γ A m n j i := by
  have hC := covDerivativeTwo_symm d Γ A hA
  simp only [covHessianTwo, covDerivativeThree]
  rw [hC n i j]
  have h1 : ∑ a, Γ a m n * covDerivativeTwo d Γ A a i j =
      ∑ a, Γ a m n * covDerivativeTwo d Γ A a j i :=
    sum_congr rfl fun a _ => by rw [hC a i j]
  have h2 : ∑ a, Γ a m i * covDerivativeTwo d Γ A n a j =
      ∑ a, Γ a m i * covDerivativeTwo d Γ A n j a :=
    sum_congr rfl fun a _ => by rw [hC n a j]
  have h3 : ∑ a, Γ a m j * covDerivativeTwo d Γ A n i a =
      ∑ a, Γ a m j * covDerivativeTwo d Γ A n a i :=
    sum_congr rfl fun a _ => by rw [hC n i a]
  rw [h1, h2, h3]
  ring

theorem covDerivativeThree_eq_bundleD2 (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (C : ι → ι → ι → R) (m i j k : ι) :
    covDerivativeThree d Γ C m i j k =
      bundleD2 d (cotangentConnection Γ) Γ m C i j k := by
  simp only [bundleD2, bundleD, cotangentConnection, covDerivativeThree,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sum_neg_distrib]
  ring

/-- A covariant derivative commutes with contraction of two covariant indices. -/
theorem covDerivativeThree_trace (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (C : ι → ι → ι → R) (m k : ι) :
    d m (∑ i, ∑ j, P i j * C i j k) -
        (∑ a, Γ a m k * (∑ i, ∑ j, P i j * C i j a)) =
      ∑ i, ∑ j, P i j * covDerivativeThree d Γ C m i j k := by
  have hh := bundleD_contraction d (cotangentConnection Γ) Γ P hP m C k
  simp only [← covDerivativeThree_eq_bundleD2, bundleD, cotangentConnection,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sum_neg_distrib] at hh
  simpa only [sub_eq_add_neg] using hh

/-- Differentiated contracted Bianchi has a symmetric pair of free indices. -/
theorem differentiated_contracted_bianchi_symm
    (d : ι → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : ι → ι → ι → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (A : ι → ι → R) (S : R)
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ A i l k) = d k S)
    (j k : ι) :
    (∑ i, ∑ l, P i l * covHessianTwo d Γ A j i l k) =
      ∑ i, ∑ l, P i l * covHessianTwo d Γ A k i l j := by
  have hV (k : ι) : (∑ i, ∑ l, P i l * covDerivativeTwo d Γ A i l k) =
      (1/2:ℝ) • d k S := by
    rw [← hB, smul_smul]
    norm_num
  simp only [covHessianTwo, ← covDerivativeThree_trace d Γ P hP, hV,
    Derivation.map_smul, hd j k, hΓ _ j k]

/-- Covariant differentiation commutes with the trace of a two-tensor. -/
theorem tensorTrace_derivative (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (A : ι → ι → R) (m : ι) :
    d m (∑ i, ∑ j, P i j * A i j) = ∑ i, ∑ j, P i j * covDerivativeTwo d Γ A m i j := by
  have hh := bundleD_contraction d (fun _ (_ _ : Unit) => (0:R)) Γ P hP m
    (fun i j (_ : Unit) => A i j) ()
  simpa only [bundleD, bundleD2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    zero_mul, sum_const_zero, add_zero, Pi.sub_apply, covDerivativeTwo] using hh

theorem covHessianTwo_eq_covDerivativeTwo (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (m n i j : ι) :
    covHessianTwo d Γ A m n i j = covDerivativeTwo d Γ (covDerivativeTwo d Γ A n) m i j -
      ∑ a, Γ a m n * covDerivativeTwo d Γ A a i j := by
  simp only [covHessianTwo, covDerivativeThree, covDerivativeTwo]
  ring

/-- The Hessian of a trace is the trace of the tensor Hessian. -/
theorem scalar_hessian_trace (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (A : ι → ι → R) (m n : ι) :
    d m (d n (∑ i, ∑ j, P i j * A i j)) -
        (∑ a, Γ a m n * d a (∑ i, ∑ j, P i j * A i j)) =
      ∑ i, ∑ j, P i j * covHessianTwo d Γ A m n i j := by
  simp only [tensorTrace_derivative d Γ P hP, covHessianTwo_eq_covDerivativeTwo,
    mul_sub, sum_sub_distrib]
  congr 1
  simp only [mul_sum]
  calc
    _ = ∑ a, ∑ j, ∑ i, Γ a m n * (P i j * covDerivativeTwo d Γ A a i j) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j, ∑ a, ∑ i, Γ a m n * (P i j * covDerivativeTwo d Γ A a i j) := sum_comm
    _ = ∑ j, ∑ i, ∑ a, Γ a m n * (P i j * covDerivativeTwo d Γ A a i j) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, ∑ a, Γ a m n * (P i j * covDerivativeTwo d Γ A a i j) := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Differentiated contracted Bianchi identifies the trace Hessian with twice
the derivative of the Ricci divergence. -/
theorem differentiated_contracted_bianchi_trace
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (A : ι → ι → R) (S : R) (hS : S = ∑ i, ∑ j, P i j * A i j)
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ A i l k) = d k S)
    (j k : ι) :
    (∑ i, ∑ l, P i l * covHessianTwo d Γ A j k i l) =
      (2:ℝ) • (∑ i, ∑ l, P i l * covHessianTwo d Γ A j i l k) := by
  rw [← scalar_hessian_trace d Γ P hP, ← hS]
  simp only [← hB, Derivation.map_smul, mul_smul_comm, ← smul_sum, ← smul_sub]
  rw [covDerivativeThree_trace d Γ P hP]
  rfl

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
