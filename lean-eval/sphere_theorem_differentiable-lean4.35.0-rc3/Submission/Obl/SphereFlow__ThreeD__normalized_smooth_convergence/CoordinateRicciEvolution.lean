import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciEvolution

/-!
# Evolution of the coordinate Ricci formula

This specializes the covariant evolution identity to the actual Christoffel
and Ricci formulas, using the accepted symmetry and Bianchi identities.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

theorem christ_metric_compatible (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0) (m i j : Fin n) :
    d m (g i j) = ∑ k, (christ (fun a => ⇑(d a)) g P k m i * g k j +
      g i k * christ (fun a => ⇑(d a)) g P k m j) := by
  have h1 : (bAM d g P m).transpose * Matrix.of g = bNM d g m := by
    rw [A_eq, Matrix.transpose_mul, Matrix.transpose_transpose, PT_eq P hP,
      Matrix.mul_assoc, PG_eq g P hPg, Matrix.mul_one]
  have h2 : Matrix.of g * bAM d g P m = (bNM d g m).transpose := by
    rw [A_eq, ← Matrix.mul_assoc, GP_eq g P hgP, Matrix.one_mul]
  have hh := congrArg (fun N : Matrix (Fin n) (Fin n) R => N i j) (dg_eq d g hg m)
  rw [← h2, ← h1] at hh
  simpa only [bdM_apply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, bAM, sum_add_distrib] using hh

theorem christ_inverse_compatible (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0) (m i j : Fin n) :
    d m (P i j) = -∑ k,
      (P k j * christ (fun a => ⇑(d a)) g P i m k +
       P i k * christ (fun a => ⇑(d a)) g P j m k) := by
  have hh := congrArg (fun N : Matrix (Fin n) (Fin n) R => N i j)
    (nablaP d g P hg hP hgP hPg m)
  simpa only [bdM_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, bAM, sum_add_distrib,
    mul_comm (P _ _)] using hh

theorem christ_curvature_trace (d : Fin n → Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0) (j k : Fin n) :
    ricci (fun a => ⇑(d a)) g P j k =
      ∑ i, baseCurvature d (christ (fun a => ⇑(d a)) g P) i i j k := by
  rw [ricci_eq_F d g P hg hP hgP hPg]
  simp only [baseCurvature, bundleCurvature, bFM, bdM_apply, bAM,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    sum_sub_distrib, sum_add_distrib]
  ring

theorem coordinate_contracted_bianchi
    (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0) (l : Fin n) :
    (2:ℝ) • (∑ i, ∑ k, P i k * covDerivativeTwo d (christ (fun a => ⇑(d a)) g P)
      (ricci (fun a => ⇑(d a)) g P) i k l) = d l (scal (fun a => ⇑(d a)) g P) := by
  have hb := contracted_bianchi_abstract d hd g P hg hP hgP hPg l
  have he : (∑ i, ∑ k, P i k * covDerivativeTwo d (christ (fun a => ⇑(d a)) g P)
      (ricci (fun a => ⇑(d a)) g P) i k l) =
        (1/2:ℝ) • d l (scal (fun a => ⇑(d a)) g P) := by
    simpa only [covDerivativeTwo, sum_add_distrib, sub_sub] using hb
  rw [he, smul_smul]
  norm_num

theorem ricci_evolution_coordinate
    (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * ricci (fun a => ⇑(d a)) g P i j) (j k : Fin n) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let Rc := ricci (fun a => ⇑(d a)) g P
    dt (Rc j k) - bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry Rc) (j,k) =
      ∑ i, ∑ l, P i l * ∑ p,
        (baseCurvature d Γ p i j k * Rc p l + baseCurvature d Γ p i j l * Rc k p +
         baseCurvature d Γ p i k j * Rc p l + baseCurvature d Γ p i k l * Rc j p) := by
  dsimp only
  apply ricci_evolution_covariant d dt hd hdt g P _ hg hP
    (ricci_symm_abstract d hd g P hg hP hgP hPg) hPg _
    (christ_symm d g P hg) (christ_metric_compatible d g P hg hP hgP hPg)
    (christ_inverse_compatible d g P hg hP hgP hPg) hflow
    (christ_curvature_trace d g P hg hP hgP hPg) (scal (fun a => ⇑(d a)) g P) rfl
  exact coordinate_contracted_bianchi d hd g P hg hP hgP hPg

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
