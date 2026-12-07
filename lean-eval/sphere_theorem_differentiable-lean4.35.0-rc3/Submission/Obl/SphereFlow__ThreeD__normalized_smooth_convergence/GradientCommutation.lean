import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleCalculus

/-!
# Commutation for a bundle-valued one-form

The connection on the new covariant index contributes the base curvature,
in addition to the curvature acting on the original fibre indices.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The induced connection on a bundle-valued one-form. -/
noncomputable def bundleD1 (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i : ι) (B : ι → κ → R) : ι → κ → R := fun j =>
  bundleD d A i (B j) - ∑ k, Γ k i j • B k

/-- The base connection's curvature, with the output index first. -/
noncomputable def baseCurvature (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (k i j l : ι) : R :=
  bundleCurvature d (fun i k l => Γ k i l) i j k l

/-- The curvature commutator on a bundle-valued one-form. -/
theorem bundleD1_commutator (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i j m : ι) (B : ι → κ → R) (a : κ) :
    bundleD1 d A Γ i (bundleD1 d A Γ j B) m a -
      bundleD1 d A Γ j (bundleD1 d A Γ i B) m a =
        (∑ b, bundleCurvature d A i j a b * B m b) -
          ∑ k, baseCurvature d Γ k i j m * B k a := by
  have hc := bundleD_commutator d hd A i j (B m) a
  have hs (i j : ι) :
      (∑ k, ∑ l, Γ k i m * (Γ l j k * B l a)) =
        ∑ k, ∑ l, Γ k j l * Γ l i m * B k a := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp only [bundleD1, bundleD_sub, bundleD_sum, bundleD_smul, Pi.sub_apply,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    baseCurvature, bundleCurvature, mul_sub, sub_mul, mul_sum, sum_mul,
    sum_sub_distrib, sum_add_distrib, add_mul]
  rw [hs i j, hs j i]
  simp only [bundleCurvature, sub_mul, add_mul, sum_mul, sum_sub_distrib, sum_add_distrib] at hc
  linear_combination hc

/-- The covariant Hessian of a section has antisymmetric part equal to curvature. -/
theorem bundle_hessian_swap (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (i j : ι) (u : κ → R) (a : κ) :
    bundleD1 d A Γ i (fun k => bundleD d A k u) j a -
      bundleD1 d A Γ j (fun k => bundleD d A k u) i a =
        ∑ b, bundleCurvature d A i j a b * u b := by
  simp only [bundleD1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∑ k, Γ k i j * bundleD d A k u a = ∑ k, Γ k j i * bundleD d A k u a :=
    sum_congr rfl fun k _ => by rw [hΓ k i j]
  rw [h]
  linear_combination bundleD_commutator d hd A i j u a

/-- The induced connection on a bundle-valued two-tensor. -/
noncomputable def bundleD2 (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i : ι) (H : ι → ι → κ → R) : ι → ι → κ → R := fun j k =>
  bundleD d A i (H j k) - ∑ l, Γ l i j • H l k - ∑ l, Γ l i k • H j l

lemma bundleD2_of_derivative (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i j k : ι) (B : ι → κ → R) :
    bundleD2 d A Γ i (fun j => bundleD1 d A Γ j B) j k =
      bundleD1 d A Γ i (bundleD1 d A Γ j B) k -
        ∑ l, Γ l i j • bundleD1 d A Γ l B k := by
  ext a
  simp only [bundleD2, bundleD1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma bundleD2_commutator (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (i j k : ι) (B : ι → κ → R) (a : κ) :
    bundleD2 d A Γ i (fun j => bundleD1 d A Γ j B) j k a -
      bundleD2 d A Γ j (fun i => bundleD1 d A Γ i B) i k a =
        (∑ b, bundleCurvature d A i j a b * B k b) -
          ∑ l, baseCurvature d Γ l i j k * B l a := by
  rw [bundleD2_of_derivative, bundleD2_of_derivative]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∑ l, Γ l i j * bundleD1 d A Γ l B k a =
      ∑ l, Γ l j i * bundleD1 d A Γ l B k a :=
    sum_congr rfl fun l _ => by rw [hΓ l i j]
  rw [h]
  linear_combination bundleD1_commutator d hd A Γ i j k B a

lemma bundleD2_alternating (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i j k : ι) (H : ι → ι → κ → R) (a : κ) :
    bundleD2 d A Γ i H j k a - bundleD2 d A Γ i H k j a =
      bundleD2 d A Γ i (fun j k => H j k - H k j) j k a := by
  simp only [bundleD2, bundleD_sub, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_sub, sum_sub_distrib]
  ring

/-- Covariant derivative of an endomorphism-valued two-tensor. -/
noncomputable def bundleEnd2D (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i : ι) (F : ι → ι → κ → κ → R) (j k : ι) (a b : κ) : R :=
  d i (F j k a b) + ∑ c, (A i a c * F j k c b - F j k a c * A i c b) -
    ∑ l, Γ l i j * F l k a b - ∑ l, Γ l i k * F j l a b

lemma bundleD2_endomorphism_apply (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (F : ι → ι → κ → κ → R) (i j k : ι) (u : κ → R) (a : κ) :
    bundleD2 d A Γ i (fun j k a => ∑ b, F j k a b * u b) j k a =
      (∑ b, bundleEnd2D d A Γ i F j k a b * u b) +
        ∑ b, F j k a b * bundleD d A i u b := by
  have hA : ∑ b, ∑ c, A i a b * (F j k b c * u c) =
      ∑ b, ∑ c, A i a c * F j k c b * u b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  have hB : ∑ b, ∑ c, F j k a b * (A i b c * u c) =
      ∑ b, ∑ c, F j k a c * A i c b * u b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  have hΓ₁ : ∑ l, ∑ b, Γ l i j * (F l k a b * u b) =
      ∑ b, ∑ l, Γ l i j * F l k a b * u b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
  have hΓ₂ : ∑ l, ∑ b, Γ l i k * (F j l a b * u b) =
      ∑ b, ∑ l, Γ l i k * F j l a b * u b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
  simp only [bundleD2, bundleD, bundleEnd2D, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, mul_add,
    add_mul, sub_mul, mul_sum, sum_mul, sum_add_distrib, sum_sub_distrib]
  rw [hA, hB, hΓ₁, hΓ₂]
  have h : ∑ b, u b * d i (F j k a b) = ∑ b, d i (F j k a b) * u b :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

/-- Commuting the first and third covariant derivatives of a section. -/
theorem bundle_third_derivative_commutator (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (i j m : ι) (u : κ → R) (a : κ) :
    let H := fun i => bundleD1 d A Γ i (fun k => bundleD d A k u)
    bundleD2 d A Γ i H j m a - bundleD2 d A Γ m H i j a =
      (∑ b, bundleCurvature d A i m a b * bundleD d A j u b) -
      (∑ k, baseCurvature d Γ k i m j * bundleD d A k u a) +
      (∑ b, bundleEnd2D d A Γ i (bundleCurvature d A) j m a b * u b) +
        ∑ b, bundleCurvature d A j m a b * bundleD d A i u b := by
  let H := fun i => bundleD1 d A Γ i (fun k => bundleD d A k u)
  change bundleD2 d A Γ i H j m a - bundleD2 d A Γ m H i j a = _
  have hH : (fun j k => H j k - H k j) =
      (fun j k a => ∑ b, bundleCurvature d A j k a b * u b) := by
    funext j k a
    exact bundle_hessian_swap d hd A Γ hΓ j k u a
  have h1 := bundleD2_alternating d A Γ i j m H a
  rw [hH, bundleD2_endomorphism_apply] at h1
  have h2 := bundleD2_commutator d hd A Γ hΓ i m j (fun k => bundleD d A k u) a
  change bundleD2 d A Γ i H m j a - bundleD2 d A Γ m H i j a = _ at h2
  linear_combination h1 + h2

/-- A parallel inverse metric commutes with covariant contraction. -/
theorem bundleD_contraction (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) =
      -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (m : ι) (H : ι → ι → κ → R) (a : κ) :
    bundleD d A m (∑ i, ∑ j, P i j • H i j) a =
      ∑ i, ∑ j, P i j * bundleD2 d A Γ m H i j a := by
  have h1 : ∑ i, ∑ j, ∑ k, P k j * Γ i m k * H i j a =
      ∑ i, ∑ j, ∑ k, P i j * (Γ k m i * H k j a) := by
    calc
      _ = ∑ k, ∑ j, ∑ i, P k j * Γ i m k * H i j a := by
        rw [sum_comm]
        simp_rw [sum_comm (f := fun i k => P k _ * Γ i m k * H i _ a)]
        rw [sum_comm]
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => by ring
  have h2 : ∑ i, ∑ j, ∑ k, P i k * Γ j m k * H i j a =
      ∑ i, ∑ j, ∑ k, P i j * (Γ k m j * H i k a) := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp only [bundleD_sum, bundleD_smul, Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hP, bundleD2, neg_mul, sum_mul,
    mul_sum, mul_sub, add_mul, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [h1, h2]
  ring

/-- The rough Laplacian on a bundle-valued one-form. -/
noncomputable def bundleLap1 (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (B : ι → κ → R) : ι → κ → R := fun m =>
  ∑ i, ∑ j, P i j • bundleD2 d A Γ i (fun j => bundleD1 d A Γ j B) j m

/-- The gradient commutator for the rough Laplacian. The three error terms are
base curvature times the gradient, bundle curvature times the gradient, and a
covariant derivative of bundle curvature times the section. -/
theorem bundleLap_gradient_commutator (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (P : ι → ι → R)
    (hPs : ∀ i j, P i j = P j i)
    (hPd : ∀ m i j, d m (P i j) =
      -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (m : ι) (u : κ → R) (a : κ) :
    bundleLap1 d A Γ P (fun k => bundleD d A k u) m a -
      bundleD d A m (bundleLap d A Γ P u) a =
        ∑ i, ∑ j, P i j *
          (2 * (∑ b, bundleCurvature d A i m a b * bundleD d A j u b) -
            (∑ k, baseCurvature d Γ k i m j * bundleD d A k u a) +
            ∑ b, bundleEnd2D d A Γ i (bundleCurvature d A) j m a b * u b) := by
  let H := fun i => bundleD1 d A Γ i (fun k => bundleD d A k u)
  have hlap : bundleLap d A Γ P u = ∑ i, ∑ j, P i j • H i j := rfl
  have hc := bundleD_contraction d A Γ P hPd m H a
  rw [← hlap] at hc
  have he : bundleLap1 d A Γ P (fun k => bundleD d A k u) m a =
      ∑ i, ∑ j, P i j * bundleD2 d A Γ i H j m a := by
    simp only [bundleLap1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, H]
  rw [he, hc, ← sum_sub_distrib]
  simp only [← sum_sub_distrib, ← mul_sub]
  simp_rw [show ∀ i j, bundleD2 d A Γ i H j m a - bundleD2 d A Γ m H i j a =
      (∑ b, bundleCurvature d A i m a b * bundleD d A j u b) -
      (∑ k, baseCurvature d Γ k i m j * bundleD d A k u a) +
      (∑ b, bundleEnd2D d A Γ i (bundleCurvature d A) j m a b * u b) +
        ∑ b, bundleCurvature d A j m a b * bundleD d A i u b from
      fun i j => bundle_third_derivative_commutator d hd A Γ hΓ i j m u a]
  have hcross : ∑ i, ∑ j, P i j *
      (∑ b, bundleCurvature d A j m a b * bundleD d A i u b) =
        ∑ i, ∑ j, P i j *
          (∑ b, bundleCurvature d A i m a b * bundleD d A j u b) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hPs j i]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [hcross]
  have htwo : ∑ i, ∑ j, P i j *
      (2 * ∑ b, bundleCurvature d A i m a b * bundleD d A j u b) =
        2 * ∑ i, ∑ j, P i j *
          (∑ b, bundleCurvature d A i m a b * bundleD d A j u b) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [htwo]
  ring

/-- Differentiating a tensor heat equation. Together with the norm evolution
identity, this expresses the first derivative's reaction terms explicitly. -/
theorem bundle_gradient_evolution (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (P : ι → ι → R)
    (hPs : ∀ i j, P i j = P j i)
    (hPd : ∀ m i j, d m (P i j) =
      -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (u F : κ → R) (hflow : (fun a => dt (u a)) = bundleLap d A Γ P u + F)
    (m : ι) (a : κ) :
    dt (bundleD d A m u a) - bundleLap1 d A Γ P (fun k => bundleD d A k u) m a =
      bundleD d A m F a + (∑ b, dt (A m a b) * u b) -
        ∑ i, ∑ j, P i j *
          (2 * (∑ b, bundleCurvature d A i m a b * bundleD d A j u b) -
            (∑ k, baseCurvature d Γ k i m j * bundleD d A k u a) +
            ∑ b, bundleEnd2D d A Γ i (bundleCurvature d A) j m a b * u b) := by
  have hc := bundleLap_gradient_commutator d hd A Γ hΓ P hPs hPd m u a
  rw [bundleD_time_derivative d dt hdt, hflow, bundleD_add]
  simp only [Pi.add_apply]
  linear_combination -hc

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
