import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantTrace

/-!
# Ricci evolution from Palatini and contracted Bianchi
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type*} [Fintype ι]

theorem bundleLap_covTwo_eq (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P A : ι → ι → R) (i j : ι) :
    bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry A) (i,j) =
      ∑ m, ∑ n, P m n * covHessianTwo d Γ A m n i j := by
  simp only [covHessianTwo_eq_bundleD1, bundleLap, bundleD1, Finset.sum_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- Ricci satisfies a tensor heat equation. The reaction is left as curvature
actions so this theorem applies in every finite dimension and over any real
differential algebra. -/
theorem ricci_evolution_covariant [DecidableEq ι]
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : ι → ι → R) (hg : ∀ i j, g i j = g j i)
    (hPs : ∀ i j, P i j = P j i) (hRcs : ∀ i j, Rc i j = Rc j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : ι → ι → ι → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (hRc : ∀ j k, Rc j k = ∑ i, baseCurvature d Γ i i j k)
    (S : R) (hS : S = ∑ i, ∑ j, P i j * Rc i j)
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (j k : ι) :
    dt (Rc j k) - bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry Rc) (j,k) =
      ∑ i, ∑ l, P i l * ∑ p,
        (baseCurvature d Γ p i j k * Rc p l + baseCurvature d Γ p i j l * Rc k p +
         baseCurvature d Γ p i k j * Rc p l + baseCurvature d Γ p i k l * Rc j p) := by
  let H := covHessianTwo d Γ Rc
  have hs : ∀ m n i j, H m n i j = H m n j i := covHessianTwo_symm d Γ Rc hRcs
  have hv := ricci_variation_hessian d dt hdt g P Rc hg hPg Γ hΓ hmet hP hflow hRc j k
  change dt (Rc j k) = -(∑ i, ∑ l, P i l * (H i j k l + H i k j l - H i l j k)) +
    ∑ i, ∑ l, P i l * (H j i k l + H j k i l - H j l i k) at hv
  have ht : (∑ i, ∑ l, P i l * H j k i l) = 2 * (∑ i, ∑ l, P i l * H j i k l) := by
    have hh := differentiated_contracted_bianchi_trace d Γ P hP Rc S hS hB j k
    change (∑ i, ∑ l, P i l * H j k i l) =
      (2:ℝ) • (∑ i, ∑ l, P i l * H j i l k) at hh
    have he : (∑ i, ∑ l, P i l * H j i l k) = ∑ i, ∑ l, P i l * H j i k l :=
      sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hs j i l k]
    rw [he, two_smul, ← two_mul] at hh
    exact hh
  have ht' : (∑ i, ∑ l, P i l * H j l i k) = ∑ i, ∑ l, P i l * H j i k l := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hPs l i, hs j i l k]
  have hdv : (∑ i, ∑ l, P i l * H j i k l) = ∑ i, ∑ l, P i l * H k i j l := by
    calc
      _ = ∑ i, ∑ l, P i l * H j i l k :=
        sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hs j i k l]
      _ = ∑ i, ∑ l, P i l * H k i l j :=
        differentiated_contracted_bianchi_symm d hd Γ hΓ P hP Rc S hB j k
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hs k i l j]
  have hc : dt (Rc j k) - bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry Rc) (j,k) =
      ∑ i, ∑ l, P i l * ((H j i k l - H i j k l) + (H k i j l - H i k j l)) := by
    rw [bundleLap_covTwo_eq]
    change dt (Rc j k) - (∑ i, ∑ l, P i l * H i l j k) = _
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at hv ⊢
    rw [ht, ht'] at hv
    linear_combination hv + hdv
  have hc1 (i l : ι) : H j i k l - H i j k l =
      (∑ p, baseCurvature d Γ p i j k * Rc p l) +
        ∑ p, baseCurvature d Γ p i j l * Rc k p := by
    have hh := covHessianTwo_commutator d hd Γ hΓ Rc i j k l
    change H i j k l - H j i k l = _ at hh
    linear_combination -hh
  have hc2 (i l : ι) : H k i j l - H i k j l =
      (∑ p, baseCurvature d Γ p i k j * Rc p l) +
        ∑ p, baseCurvature d Γ p i k l * Rc j p := by
    have hh := covHessianTwo_commutator d hd Γ hΓ Rc i k j l
    change H i k j l - H k i j l = _ at hh
    linear_combination -hh
  rw [hc]
  simp only [hc1, hc2, sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
