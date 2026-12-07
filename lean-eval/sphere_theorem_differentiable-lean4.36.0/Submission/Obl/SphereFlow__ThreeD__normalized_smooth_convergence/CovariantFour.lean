import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantTrace

/-!
# Covariant four-tensors, contractions and lowering
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type*} [Fintype ι]

def covDerivativeFour (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : ι → ι → ι → ι → R) (m i j k l : ι) : R :=
  d m (C i j k l) - (∑ a, Γ a m i * C a j k l) - (∑ a, Γ a m j * C i a k l) -
    (∑ a, Γ a m k * C i j a l) - ∑ a, Γ a m l * C i j k a

theorem covDerivativeFour_neg (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : ι → ι → ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ (fun i j k l => -C i j k l) m i j k l =
      -covDerivativeFour d Γ C m i j k l := by
  simp only [covDerivativeFour, map_neg, mul_neg, sum_neg_distrib]
  ring

theorem covDerivativeFour_first_swap (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : ι → ι → ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ (fun i j k l => C j i k l) m i j k l =
      covDerivativeFour d Γ C m j i k l := by
  simp only [covDerivativeFour]
  ring

theorem covDerivativeFour_last_swap (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : ι → ι → ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ (fun i j k l => C i j l k) m i j k l =
      covDerivativeFour d Γ C m i j l k := by
  simp only [covDerivativeFour]
  ring

theorem covDerivativeFour_pair_swap (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : ι → ι → ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ (fun i j k l => C k l i j) m i j k l =
      covDerivativeFour d Γ C m k l i j := by
  simp only [covDerivativeFour]
  ring

/-- Covariant differentiation preserves the algebraic curvature symmetries. -/
theorem covDerivativeFour_symmetries (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (C : ι → ι → ι → ι → R)
    (hfirst : ∀ i j k l, C i j k l = -C j i k l)
    (hlast : ∀ i j k l, C i j k l = -C i j l k)
    (hpair : ∀ i j k l, C i j k l = C k l i j) (m : ι) :
    (∀ i j k l, covDerivativeFour d Γ C m i j k l = -covDerivativeFour d Γ C m j i k l) ∧
    (∀ i j k l, covDerivativeFour d Γ C m i j k l = -covDerivativeFour d Γ C m i j l k) ∧
    (∀ i j k l, covDerivativeFour d Γ C m i j k l = covDerivativeFour d Γ C m k l i j) := by
  have h1 : (fun i j k l => C j i k l) = (fun i j k l => -C i j k l) := by
    funext i j k l
    exact hfirst j i k l
  have h2 : (fun i j k l => C i j l k) = (fun i j k l => -C i j k l) := by
    funext i j k l
    exact hlast i j l k
  have h3 : (fun i j k l => C k l i j) = C := by
    funext i j k l
    exact hpair k l i j
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    have hh := covDerivativeFour_first_swap d Γ C m i j k l
    rw [h1, covDerivativeFour_neg] at hh
    linear_combination -hh
  · intro i j k l
    have hh := covDerivativeFour_last_swap d Γ C m i j k l
    rw [h2, covDerivativeFour_neg] at hh
    linear_combination -hh
  · intro i j k l
    have hh := covDerivativeFour_pair_swap d Γ C m i j k l
    rw [h3] at hh
    exact hh

theorem covDerivativeFour_as_bundleD2 (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (C : ι → ι → ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ C m i j k l =
      bundleD2 d (covTwoConnection Γ) Γ m
        (fun i l => Function.uncurry (fun j k => C i j k l)) i l (j,k) := by
  simp only [bundleD2, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    covTwo_derivative, Function.uncurry, covDerivativeFour]
  ring

/-- The first/fourth-index contraction commutes with covariant differentiation. -/
theorem covDerivativeFour_trace (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (C : ι → ι → ι → ι → R) (m j k : ι) :
    covDerivativeTwo d Γ (fun j k => ∑ i, ∑ l, P i l * C i j k l) m j k =
      ∑ i, ∑ l, P i l * covDerivativeFour d Γ C m i j k l := by
  let H := fun i l => Function.uncurry (fun j k => C i j k l)
  have hf : Function.uncurry (fun j k => ∑ i, ∑ l, P i l * C i j k l) =
      ∑ i, ∑ l, P i l • H i l := by
    funext ⟨j,k⟩
    simp only [H, Function.uncurry, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [covDerivativeTwo_eq, hf, bundleD_contraction d (covTwoConnection Γ) Γ P hP]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
    congrArg (P i l * ·) (covDerivativeFour_as_bundleD2 d Γ C m i j k l).symm

/-- Lowering the output index of an endomorphism. -/
def lowerEndomorphism (g F : ι → ι → R) (i j : ι) : R := ∑ a, g j a * F a i

theorem covDerivativeTwo_lower (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (g : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (F : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ (lowerEndomorphism g F) m i j =
      ∑ a, g j a * endomorphismD d (fun m a b => Γ a m b) m F a i := by
  have h1 : ∑ a, ∑ b, Γ b m j * g b a * F a i =
      ∑ b, ∑ a, Γ b m j * (g b a * F a i) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∑ a, ∑ b, g j b * Γ b m a * F a i =
      ∑ a, ∑ b, g j a * (Γ a m b * F b i) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h3 : ∑ b, ∑ a, Γ b m i * (g j a * F a b) =
      ∑ a, ∑ b, g j a * (F a b * Γ b m i) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [covDerivativeTwo, lowerEndomorphism, endomorphismD, map_sum,
    Derivation.leibniz, smul_eq_mul, hmet, mul_add, add_mul, mul_sub,
    mul_sum, sum_mul, sum_add_distrib, sum_sub_distrib]
  simp only [mul_assoc, mul_left_comm, mul_comm] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - h3

/-- Covariant differentiation commutes with lowering the output of an
endomorphism-valued two-tensor. -/
theorem covDerivativeFour_lower (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (g : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (F : ι → ι → ι → ι → R) (m i j k l : ι) :
    covDerivativeFour d Γ (fun i j => lowerEndomorphism g (F i j)) m i j k l =
      ∑ a, g l a * bundleEnd2D d (fun m a b => Γ a m b) Γ m F i j a k := by
  have he : covDerivativeFour d Γ (fun i j => lowerEndomorphism g (F i j)) m i j k l =
      covDerivativeTwo d Γ (lowerEndomorphism g (F i j)) m k l -
        (∑ a, Γ a m i * lowerEndomorphism g (F a j) k l) -
        ∑ a, Γ a m j * lowerEndomorphism g (F i a) k l := by
    simp only [covDerivativeFour, covDerivativeTwo]
    ring
  rw [he, covDerivativeTwo_lower d Γ g hmet]
  have h1 : ∑ a, Γ a m i * (∑ b, g l b * F a j b k) =
      ∑ b, g l b * (∑ a, Γ a m i * F a j b k) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∑ a, Γ a m j * (∑ b, g l b * F i a b k) =
      ∑ b, g l b * (∑ a, Γ a m j * F i a b k) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [lowerEndomorphism, h1, h2, bundleEnd2D_eq_endomorphismD,
    mul_sub, sum_sub_distrib]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
