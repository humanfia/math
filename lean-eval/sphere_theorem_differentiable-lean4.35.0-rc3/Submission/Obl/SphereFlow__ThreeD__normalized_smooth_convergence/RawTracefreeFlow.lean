import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CurvatureAction
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleLaplacian
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeBianchiCoordinates
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Ring

/-! The tracefree Ricci heat equation before the three-dimensional algebraic reduction. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

noncomputable def tracefreeRawReaction (d : Fin 3 → Derivation ℝ R R)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (g P Rc : Fin 3 → Fin 3 → R) (S : R) :
    Fin 3 → Fin 3 → R :=
  ricciReaction d Γ P Rc - (2/3:ℝ) • (fun i j => tensorSquareNorm P Rc * g i j) +
    (2/3:ℝ) • (fun i j => S * Rc i j)

theorem tracefree_flow_of_ricci_scalar_flow
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (hRc : ∀ i j, dt (Rc i j) -
      bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry Rc) (i,j) =
        ricciReaction d Γ P Rc i j)
    (hS : dt S = scalarLap d Γ P S + 2 * tensorSquareNorm P Rc) :
    (fun p : Fin 3 × Fin 3 => dt (tracefreeTensor g Rc S p.1 p.2)) =
      bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry (tracefreeTensor g Rc S)) +
        Function.uncurry (tracefreeRawReaction d Γ g P Rc S) := by
  have hg : ∀ m, bundleD d (covTwoConnection Γ) m (Function.uncurry g) = 0 := by
    intro m
    funext ⟨i,j⟩
    exact (covDerivativeTwo_eq d Γ g m i j).symm.trans
      (covDerivativeTwo_metric d Γ g hmet m i j)
  have hA : Function.uncurry (tracefreeTensor g Rc S) =
      Function.uncurry Rc - (1/3:ℝ) • (S • Function.uncurry g) := rfl
  rw [hA, bundleLap_sub, bundleLap_real_smul,
    bundleLap_parallel_mul d _ Γ P _ hg]
  funext ⟨i,j⟩
  have hR := hRc i j
  simp only [tracefreeTensor, tracefreeRawReaction, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Function.uncurry, map_sub, Derivation.map_smul,
    Derivation.leibniz, smul_eq_mul, hS, hflow]
  simp only [smul_eq_mul, mul_add, add_mul, mul_neg, neg_mul, two_mul] at hR ⊢
  rw [sub_eq_iff_eq_add.mp hR]
  simp only [mul_comm (g i j)]
  module

theorem tracefree_evolution_coordinate
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i)
    (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * ricci (fun a => ⇑(d a)) g P i j) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let Rc := ricci (fun a => ⇑(d a)) g P
    let S := scal (fun a => ⇑(d a)) g P
    let A := tracefreeTensor g Rc S
    (fun p : Fin 3 × Fin 3 => dt (A p.1 p.2)) =
      bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry A) +
        Function.uncurry (tracefreeRawReaction d Γ g P Rc S) := by
  dsimp only
  apply tracefree_flow_of_ricci_scalar_flow d dt _ g P _ _
    (christ_metric_compatible d g P hg hP hgP hPg) hflow
  · intro i j
    rw [ricciReaction_eq d hd]
    exact ricci_evolution_coordinate d dt hd hdt g P hg hP hgP hPg hflow i j
  · have hs := scal_evolution_abstract d dt hd hdt g P hg hP hgP hPg (fun i j => by
      rw [hflow, ← ricci_symm_abstract d hd g P hg hP hgP hPg i j]
      ring)
    simpa only [lap, scalarLap, ricSq, tensorSquareNorm, bundlePair, prolongedMetric,
      Fintype.sum_prod_type, Function.uncurry] using hs

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
