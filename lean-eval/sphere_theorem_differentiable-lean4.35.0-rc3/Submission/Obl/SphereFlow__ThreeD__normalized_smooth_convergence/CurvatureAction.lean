import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateCurvatureBounds

/-!
# Curvature action and the Ricci reaction

Writing the reaction as a contraction of curvature acting on Ricci makes
its covariant derivative follow from the general endomorphism product rule.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type*} [Fintype ι]

noncomputable def curvatureAction (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (i j k l : ι) : R :=
  ∑ p : ι × ι, bundleCurvature d (covTwoConnection Γ) i j (k,l) p * A p.1 p.2

open Classical in
theorem curvatureAction_eq (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (i j k l : ι) :
    curvatureAction d Γ A i j k l =
      -(∑ p, baseCurvature d Γ p i j k * A p l) -
        ∑ p, baseCurvature d Γ p i j l * A k p := by
  simp only [curvatureAction, covTwoConnection, bundleCurvature_prolonged d hd,
    cotangent_curvature, Fintype.sum_prod_type, sub_mul, ite_mul, zero_mul,
    sum_sub_distrib, neg_mul, sum_ite_eq, mem_univ, ite_true, sum_ite_irrel,
    sum_const_zero, sum_neg_distrib]
  ring

theorem covDerivativeFour_standard_bundleD2 (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (C : ι → ι → ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ C m i j k l =
      bundleD2 d (covTwoConnection Γ) Γ m
        (fun i j => Function.uncurry (C i j)) i j (k,l) := by
  simp only [bundleD2, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    covTwo_derivative, Function.uncurry, covDerivativeFour]
  ring

/-- The covariant derivative of curvature acting on a tensor has two terms. -/
theorem curvatureAction_derivative (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ (curvatureAction d Γ A) m i j k l =
      (∑ p : ι × ι, bundleEnd2D d (covTwoConnection Γ) Γ m
        (bundleCurvature d (covTwoConnection Γ)) i j (k,l) p * A p.1 p.2) +
      ∑ p : ι × ι, bundleCurvature d (covTwoConnection Γ) i j (k,l) p *
        covDerivativeTwo d Γ A m p.1 p.2 := by
  rw [covDerivativeFour_standard_bundleD2]
  have he : (fun i j => Function.uncurry (curvatureAction d Γ A i j)) =
      (fun i j a => ∑ p, bundleCurvature d (covTwoConnection Γ) i j a p *
        Function.uncurry A p) := rfl
  rw [he, bundleD2_endomorphism_apply]
  simp only [Function.uncurry, covDerivativeTwo_eq]

/-- Ricci's reaction as the contraction of curvature acting on Ricci. -/
noncomputable def ricciReaction (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P A : ι → ι → R) (j k : ι) : R :=
  -(∑ i, ∑ l, P i l * (curvatureAction d Γ A i j k l + curvatureAction d Γ A i k j l))

theorem ricciReaction_eq (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : ι → ι → ι → R) (P A : ι → ι → R) (j k : ι) :
    ricciReaction d Γ P A j k =
      ∑ i, ∑ l, P i l * ∑ p,
        (baseCurvature d Γ p i j k * A p l + baseCurvature d Γ p i j l * A k p +
         baseCurvature d Γ p i k j * A p l + baseCurvature d Γ p i k l * A j p) := by
  simp only [ricciReaction, curvatureAction_eq d hd, mul_add, mul_sub, mul_neg,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  ring

theorem covDerivativeTwo_neg (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ (fun i j => -A i j) m i j = -covDerivativeTwo d Γ A m i j := by
  simp only [covDerivativeTwo, map_neg, mul_neg, sum_neg_distrib]
  ring

theorem covDerivativeTwo_transpose (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ (fun i j => A j i) m i j = covDerivativeTwo d Γ A m j i := by
  simp only [covDerivativeTwo]
  ring

/-- Differentiation of the Ricci reaction reduces to differentiating the
four-covariant curvature action. -/
theorem ricciReaction_derivative (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (A : ι → ι → R) (m j k : ι) :
    covDerivativeTwo d Γ (ricciReaction d Γ P A) m j k =
      -(∑ i, ∑ l, P i l *
        (covDerivativeFour d Γ (curvatureAction d Γ A) m i j k l +
         covDerivativeFour d Γ (curvatureAction d Γ A) m i k j l)) := by
  let T := fun j k => ∑ i, ∑ l, P i l * curvatureAction d Γ A i j k l
  have he : ricciReaction d Γ P A = (fun j k => -(T j k + T k j)) := by
    funext j k
    simp only [ricciReaction, T, mul_add, sum_add_distrib]
  have hsum : (fun j k => T j k + T k j) = T + (fun j k => T k j) := rfl
  rw [he, covDerivativeTwo_neg, hsum, covDerivativeTwo_add,
    covDerivativeTwo_transpose d Γ T m j k]
  simp only [T, covDerivativeFour_trace d Γ P hP (curvatureAction d Γ A),
    mul_add, sum_add_distrib]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
