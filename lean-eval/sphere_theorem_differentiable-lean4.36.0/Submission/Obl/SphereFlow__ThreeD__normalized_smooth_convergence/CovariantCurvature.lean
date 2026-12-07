import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ConnectionVariation

/-!
# Covariant derivatives of induced curvature

The curvature action on a tensor is the sum of its actions on each index.
This remains true after a covariant derivative because the identity
endomorphism is parallel.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- An endomorphism acting on the old fibre and a tangent endomorphism acting
on the new covariant index. -/
noncomputable def liftEndomorphism (F : κ → κ → R) (K : ι → ι → R)
    (p q : ι × κ) : R :=
  (if p.1 = q.1 then F p.2 q.2 else 0) - (if p.2 = q.2 then K q.1 p.1 else 0)

/-- The induced connection on endomorphisms. -/
def endomorphismD (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (m : ι) (F : κ → κ → R) (a b : κ) : R :=
  d m (F a b) + ∑ c, (A m a c * F c b - F a c * A m c b)

open Classical in
theorem endomorphismD_lift (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (F : κ → κ → R) (K : ι → ι → R) (m : ι) (p q : ι × κ) :
    endomorphismD d (prolongedConnection A Γ) m (liftEndomorphism F K) p q =
      liftEndomorphism (endomorphismD d A m F)
        (endomorphismD d (fun i a b => Γ a i b) m K) p q := by
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  have hder : d m (liftEndomorphism F K (i,a) (j,b)) =
      liftEndomorphism (fun a b => d m (F a b)) (fun i j => d m (K i j)) (i,a) (j,b) := by
    simp only [liftEndomorphism, map_sub]
    congr 1 <;> split_ifs <;> simp
  simp only [endomorphismD]
  rw [hder]
  simp only [liftEndomorphism, prolongedConnection,
    Fintype.sum_prod_type, sub_mul, mul_sub, ite_mul, mul_ite,
    zero_mul, mul_zero, sum_sub_distrib, sum_add_distrib]
  simp only [sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel,
    sum_const_zero]
  split_ifs <;>
    simp only [endomorphismD, sum_sub_distrib, sum_add_distrib, sum_neg_distrib,
      sum_ite_eq, sum_ite_eq', mem_univ, ite_true, mul_comm] <;> ring

theorem endomorphismD_cotangent (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (K : ι → ι → R) (m a b : ι) :
    endomorphismD d (cotangentConnection Γ) m (fun a b => -K b a) a b =
      -endomorphismD d (fun i a b => Γ a i b) m K b a := by
  simp only [endomorphismD, cotangentConnection, map_neg]
  have hs : ∑ c, (-Γ c m a * -K b c - -K c a * -Γ b m c) =
      -(∑ c, (Γ b m c * K c a - K b c * Γ c m a)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by ring
  rw [hs]
  ring

theorem bundleEnd2D_eq_endomorphismD (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (F : ι → ι → κ → κ → R) (m i j : ι) (a b : κ) :
    bundleEnd2D d A Γ m F i j a b = endomorphismD d A m (F i j) a b -
      (∑ k, Γ k m i * F k j a b) - ∑ k, Γ k m j * F i k a b := rfl

open Classical in
/-- Naturality of the full curvature covariant derivative under adding an
index, including the two base covariant indices. -/
theorem bundleEnd2D_lift (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (F : ι → ι → κ → κ → R) (K : ι → ι → ι → ι → R)
    (m i j : ι) (p q : ι × κ) :
    bundleEnd2D d (prolongedConnection A Γ) Γ m
        (fun i j => liftEndomorphism (F i j) (K i j)) i j p q =
      liftEndomorphism (bundleEnd2D d A Γ m F i j)
        (bundleEnd2D d (fun i a b => Γ a i b) Γ m K i j) p q := by
  simp only [bundleEnd2D_eq_endomorphismD, endomorphismD_lift]
  simp only [liftEndomorphism, mul_sub, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_irrel, sum_const_zero]
  split_ifs <;> (try simp only [bundleEnd2D_eq_endomorphismD]) <;> ring

theorem bundleEnd2D_cotangent (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (K : ι → ι → ι → ι → R) (m i j a b : ι) :
    bundleEnd2D d (cotangentConnection Γ) Γ m (fun i j a b => -K i j b a) i j a b =
      -bundleEnd2D d (fun i a b => Γ a i b) Γ m K i j b a := by
  simp only [bundleEnd2D_eq_endomorphismD, endomorphismD_cotangent,
    mul_neg, sum_neg_distrib]
  ring

open Classical in
theorem bundleCurvature_covDerivative_prolonged (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (m i j : ι) (p q : ι × κ) :
    bundleEnd2D d (prolongedConnection A Γ) Γ m
        (bundleCurvature d (prolongedConnection A Γ)) i j p q =
      liftEndomorphism (bundleEnd2D d A Γ m (bundleCurvature d A) i j)
        (bundleEnd2D d (fun i a b => Γ a i b) Γ m
          (fun i j a b => baseCurvature d Γ a i j b) i j) p q := by
  have he : bundleCurvature d (prolongedConnection A Γ) =
      (fun i j => liftEndomorphism (bundleCurvature d A i j)
        (fun a b => baseCurvature d Γ a i j b)) := by
    funext i j p q
    exact bundleCurvature_prolonged d hd A Γ i j p q
  rw [he, bundleEnd2D_lift]

open Classical in
/-- Two covariant indices give two copies of the covariant derivative of
the base curvature, with the expected transposes and signs. -/
theorem covTwo_curvature_covDerivative (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : ι → ι → ι → R) (m i j : ι) (p q : ι × ι) :
    bundleEnd2D d (covTwoConnection Γ) Γ m (bundleCurvature d (covTwoConnection Γ)) i j p q =
      -(if p.1 = q.1 then bundleEnd2D d (fun i a b => Γ a i b) Γ m
          (fun i j a b => baseCurvature d Γ a i j b) i j q.2 p.2 else 0) -
        (if p.2 = q.2 then bundleEnd2D d (fun i a b => Γ a i b) Γ m
          (fun i j a b => baseCurvature d Γ a i j b) i j q.1 p.1 else 0) := by
  rw [covTwoConnection, bundleCurvature_covDerivative_prolonged d hd]
  have he : bundleCurvature d (cotangentConnection Γ) =
      (fun i j a b => -baseCurvature d Γ b i j a) := by
    funext i j a b
    exact cotangent_curvature d Γ i j a b
  rw [he]
  simp only [liftEndomorphism, bundleEnd2D_cotangent]
  split_ifs <;> ring

open Classical in
theorem abs_covTwo_curvature_covDerivative_le (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (φ : R →ₐ[ℝ] ℝ) (Γ : ι → ι → ι → R) {B : ℝ} (hB : 0 ≤ B)
    (hRm : ∀ m i j a b, |φ (bundleEnd2D d (fun i a b => Γ a i b) Γ m
      (fun i j a b => baseCurvature d Γ a i j b) i j a b)| ≤ B)
    (m i j : ι) (p q : ι × ι) :
    |φ (bundleEnd2D d (covTwoConnection Γ) Γ m
      (bundleCurvature d (covTwoConnection Γ)) i j p q)| ≤ 2*B := by
  rw [covTwo_curvature_covDerivative d hd, map_sub, map_neg]
  have hp : |φ (if p.1 = q.1 then bundleEnd2D d (fun i a b => Γ a i b) Γ m
      (fun i j a b => baseCurvature d Γ a i j b) i j q.2 p.2 else 0)| ≤ B := by
    split_ifs
    · exact hRm _ _ _ _ _
    · simpa using hB
  have hq : |φ (if p.2 = q.2 then bundleEnd2D d (fun i a b => Γ a i b) Γ m
      (fun i j a b => baseCurvature d Γ a i j b) i j q.1 p.1 else 0)| ≤ B := by
    split_ifs
    · exact hRm _ _ _ _ _
    · simpa using hB
  exact (abs_sub _ _).trans (by rw [abs_neg]; nlinarith)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
