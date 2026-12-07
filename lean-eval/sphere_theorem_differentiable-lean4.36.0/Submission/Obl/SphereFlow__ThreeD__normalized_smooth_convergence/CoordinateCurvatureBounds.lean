import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantFour
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateRicciEvolution
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ThreeDRicciAlgebra

/-!
# Curvature derivative bounds at an orthonormal evaluation point
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

theorem coordinate_riemLow_first (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (i j k l : Fin n) :
    riemLow (fun a => ⇑(d a)) g P i j k l = -riemLow (fun a => ⇑(d a)) g P j i k l := by
  simp only [riemLow]
  ring

theorem coordinate_riemLow_last (d : Fin n → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (i j k l : Fin n) :
    riemLow (fun a => ⇑(d a)) g P i j k l = -riemLow (fun a => ⇑(d a)) g P i j l k := by
  have hh := congrArg (fun N : Matrix (Fin n) (Fin n) R => N l k)
    (L_skew d hd g P hg hP i j)
  simpa only [Matrix.transpose_apply, Matrix.neg_apply, bLM, Matrix.of_apply] using hh

theorem coordinate_riemLow_pair (d : Fin n → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (i j k l : Fin n) :
    riemLow (fun a => ⇑(d a)) g P i j k l = riemLow (fun a => ⇑(d a)) g P k l i j := by
  have hder : d i (chrisK (fun a => ⇑(d a)) g j k l) - d j (chrisK (fun a => ⇑(d a)) g i k l) =
      d k (chrisK (fun a => ⇑(d a)) g l i j) - d l (chrisK (fun a => ⇑(d a)) g k i j) := by
    simp only [chrisK, Derivation.map_smul, map_add, map_sub, hg, hd]
    module
  have h1 : (∑ a, ∑ b, P a b * chrisK (fun a => ⇑(d a)) g j k a * chrisK (fun a => ⇑(d a)) g i l b) =
      ∑ a, ∑ b, P a b * chrisK (fun a => ⇑(d a)) g l i a * chrisK (fun a => ⇑(d a)) g k j b := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hP b a, chrisK_symm d g hg l i, chrisK_symm d g hg k j]
    ring
  have h2 : (∑ a, ∑ b, P a b * chrisK (fun a => ⇑(d a)) g i k a * chrisK (fun a => ⇑(d a)) g j l b) =
      ∑ a, ∑ b, P a b * chrisK (fun a => ⇑(d a)) g k i a * chrisK (fun a => ⇑(d a)) g l j b := by
    simp only [chrisK_symm d g hg k i, chrisK_symm d g hg l j]
  unfold riemLow
  rw [hder, h1, h2]

theorem coordinate_bFM_eq (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (i j a b : Fin n) :
    bFM d (bAM d g P) i j a b =
      baseCurvature d (christ (fun a => ⇑(d a)) g P) a i j b := by
  simp only [bFM, bdM_apply, bAM, baseCurvature, bundleCurvature,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, sum_sub_distrib]
  ring

/-- The coordinate Riemann tensor is the metric lowering of the connection curvature. -/
theorem coordinate_riemLow_eq_lower (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0) (i j k l : Fin n) :
    riemLow (fun a => ⇑(d a)) g P i j k l =
      ∑ a, g l a * baseCurvature d (christ (fun a => ⇑(d a)) g P) a i j k := by
  have hh := congrArg (fun N : Matrix (Fin n) (Fin n) R => Matrix.of g * N)
    (F_eq d g P hg hP hgP hPg i j)
  rw [← Matrix.mul_assoc, GP_eq g P hgP, Matrix.one_mul] at hh
  have he := congrArg (fun N : Matrix (Fin n) (Fin n) R => N l k) hh
  simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, bLM,
    coordinate_bFM_eq] using he.symm

theorem coordinate_riemLow_derivative_lower (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0) (m i j k l : Fin n) :
    let Γ := christ (fun a => ⇑(d a)) g P
    covDerivativeFour d Γ (riemLow (fun a => ⇑(d a)) g P) m i j k l =
      ∑ a, g l a * bundleEnd2D d (fun m a b => Γ a m b) Γ m
        (fun i j a b => baseCurvature d Γ a i j b) i j a k := by
  dsimp only
  have he : riemLow (fun a => ⇑(d a)) g P =
      (fun i j => lowerEndomorphism g
        (fun a b => baseCurvature d (christ (fun a => ⇑(d a)) g P) a i j b)) := by
    funext i j k l
    exact coordinate_riemLow_eq_lower d g P hg hP hgP hPg i j k l
  rw [he, covDerivativeFour_lower d _ g (christ_metric_compatible d g P hg hP hgP hPg)]

theorem coordinate_ricci_derivative_trace (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0) (m j k : Fin n) :
    let Γ := christ (fun a => ⇑(d a)) g P
    covDerivativeTwo d Γ (ricci (fun a => ⇑(d a)) g P) m j k =
      ∑ i, ∑ l, P i l * covDerivativeFour d Γ (riemLow (fun a => ⇑(d a)) g P) m i j k l :=
  covDerivativeFour_trace d _ P (christ_inverse_compatible d g P hg hP hgP hPg) _ m j k

/-- The curvature scale is controlled by the Ricci component scale in dimension three. -/
theorem coordinate_curvature_bound
    (d : Fin 3 → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hRc : ∀ i j, |φ (ricci (fun a => ⇑(d a)) g P i j)| ≤ C) (a i j b : Fin 3) :
    |φ (baseCurvature d (christ (fun a => ⇑(d a)) g P) a i j b)| ≤ 6*C := by
  let K := fun i j k l => φ (riemLow (fun a => ⇑(d a)) g P i j k l)
  have h1 : ∀ i j k l, K i j k l = -K j i k l := by
    intro i j k l
    simpa only [K, map_neg] using congrArg φ (coordinate_riemLow_first d g P i j k l)
  have h2 : ∀ i j k l, K i j k l = -K i j l k := by
    intro i j k l
    simpa only [K, map_neg] using congrArg φ (coordinate_riemLow_last d hd g P hg hP i j k l)
  have h3 : ∀ i j k l, K i j k l = K k l i j :=
    fun i j k l => congrArg φ (coordinate_riemLow_pair d hd g P hg hP i j k l)
  have htrace (j k : Fin 3) : |∑ i, K i j k i| ≤ C := by
    simpa only [ricci, map_sum, map_mul, hP0, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, K] using hRc j k
  have hb := abs_riemann_le_of_ricci_bound rfl K h1 h2 h3 hC htrace i j b a
  have hl := congrArg φ (coordinate_riemLow_eq_lower d g P hg hP hgP hPg i j b a)
  simp only [map_sum, map_mul, hg0, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true] at hl
  change K i j b a = _ at hl
  simpa only [hl] using hb

/-- In dimension three the full covariant curvature derivative is controlled
by the covariant Ricci derivative, at one orthonormal evaluation point. -/
theorem coordinate_curvature_derivative_bound
    (d : Fin 3 → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hDRc : ∀ m i j, |φ (covDerivativeTwo d (christ (fun a => ⇑(d a)) g P)
      (ricci (fun a => ⇑(d a)) g P) m i j)| ≤ B) (m i j a b : Fin 3) :
    let Γ := christ (fun a => ⇑(d a)) g P
    |φ (bundleEnd2D d (fun m a b => Γ a m b) Γ m
      (fun i j a b => baseCurvature d Γ a i j b) i j a b)| ≤ 6*B := by
  let Γ := christ (fun a => ⇑(d a)) g P
  let C := riemLow (fun a => ⇑(d a)) g P
  let D := fun i j k l => φ (covDerivativeFour d Γ C m i j k l)
  have hsym := covDerivativeFour_symmetries d Γ C (coordinate_riemLow_first d g P)
    (coordinate_riemLow_last d hd g P hg hP) (coordinate_riemLow_pair d hd g P hg hP) m
  have h1 : ∀ i j k l, D i j k l = -D j i k l := by
    intro i j k l
    simpa only [D, map_neg] using congrArg φ (hsym.1 i j k l)
  have h2 : ∀ i j k l, D i j k l = -D i j l k := by
    intro i j k l
    simpa only [D, map_neg] using congrArg φ (hsym.2.1 i j k l)
  have h3 : ∀ i j k l, D i j k l = D k l i j :=
    fun i j k l => congrArg φ (hsym.2.2 i j k l)
  have htrace (j k : Fin 3) : |∑ i, D i j k i| ≤ B := by
    have hh := congrArg φ (coordinate_ricci_derivative_trace d g P hg hP hgP hPg m j k)
    simp only [map_sum, map_mul, hP0, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true] at hh
    change φ (covDerivativeTwo d Γ (ricci (fun a => ⇑(d a)) g P) m j k) = ∑ i, D i j k i at hh
    rw [← hh]
    exact hDRc m j k
  have hb := abs_riemann_le_of_ricci_bound rfl D h1 h2 h3 hB htrace i j b a
  have hl := congrArg φ (coordinate_riemLow_derivative_lower d g P hg hP hgP hPg m i j b a)
  simp only [map_sum, map_mul, hg0, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true] at hl
  change D i j b a = _ at hl
  simpa only [hl] using hb

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
