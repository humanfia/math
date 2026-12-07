import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RawReactionAlgebra
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RawReactionDerivative
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorEnergyPair
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateGradientBounds

/-! Energy inequalities for the actual coordinate Ricci tensor under Ricci flow. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem coordinate_tracefree_energy_pair
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i)
    (hPs : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * ricci (fun a => ⇑(d a)) g P i j)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hRc : ∀ i j, |φ (ricci (fun a => ⇑(d a)) g P i j)| ≤ C)
    (hS : |φ (scal (fun a => ⇑(d a)) g P)| ≤ C)
    (hA : ∀ i j, |φ (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P)
      (scal (fun a => ⇑(d a)) g P) i j)| ≤ C) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let Rc := ricci (fun a => ⇑(d a)) g P
    let S := scal (fun a => ⇑(d a)) g P
    let A := tracefreeTensor g Rc S
    let U := tensorSquareNorm P A
    let V := tensorGradientSquare d Γ P A
    φ (dt U) ≤ φ (scalarLap d Γ P U) - 2*φ V + 900*C*φ U ∧
      φ (dt V) ≤ φ (scalarLap d Γ P V) + 800000*C*φ V := by
  let Γ := christ (fun a => ⇑(d a)) g P
  let Rc := ricci (fun a => ⇑(d a)) g P
  let S := scal (fun a => ⇑(d a)) g P
  let A := tracefreeTensor g Rc S
  let V := tensorGradientSquare d Γ P A
  have hmet := christ_metric_compatible d g P hg hPs hgP hPg
  have hP := christ_inverse_compatible d g P hg hPs hgP hPg
  have hgrad := coordinate_tracefree_gradient_bounds d hd g P hg hPs hgP hPg φ hg0 hP0
  have hRm := coordinate_curvature_bound d hd g P hg hPs hgP hPg φ hg0 hP0 hC hRc
  have hK (i j : Fin 3) (a b : Fin 3 × Fin 3) :
      |φ (bundleCurvature d (covTwoConnection Γ) i j a b)| ≤ 12*C := by
    have hh := abs_covTwo_curvature_le d hd φ Γ (by positivity : 0 ≤ 6*C) hRm i j a b
    convert hh using 1 <;> ring
  have hDK (m i j : Fin 3) (a b : Fin 3 × Fin 3) :
      |φ (bundleEnd2D d (covTwoConnection Γ) Γ m
        (bundleCurvature d (covTwoConnection Γ)) i j a b)| ≤ 84*Real.sqrt (φ V) := by
    have hh := abs_covTwo_curvature_covDerivative_le d hd φ Γ (by positivity)
      hgrad.2.2.1 m i j a b
    convert hh using 1 <;> ring
  apply tensor_energy_pair_at d dt hd hdt g P Rc A (tracefreeRawReaction d Γ g P Rc S)
    hg hPs hgP hPg Γ (BianchiAux.christ_symm d g P hg) hmet hP hflow
    (tracefree_evolution_coordinate d dt hd hdt g P hg hPs hgP hPg hflow)
    φ hP0 hC hRc hA
  · intro i j
    rw [tracefreeRawReaction_eval d hd g P hg hPs hgP hPg φ hg0 hP0]
    apply abs_tracefreeReactionPolynomial_le _ _ hC (Real.sqrt_nonneg _) hS hA
    intro k l
    rw [tensorSquareNorm_eval φ P hP0]
    simpa only [arraySqNorm, Fintype.sum_prod_type] using
      abs_array_component_le_sqrt (fun p : Fin 3 × Fin 3 => φ (A p.1 p.2)) (k,l)
  · exact abs_tracefreeRawReaction_derivative_le d Γ g P Rc S hPs hP hmet φ hg0 hP0
      hC (Real.sqrt_nonneg _) hRc hS hgrad.1 hgrad.2.1 hK hDK
  · exact hgrad.2.1
  · exact hRm
  · exact hgrad.2.2.1

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
