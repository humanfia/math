import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateEnergy

/-! A named-component interface that avoids unfolding large smooth local algebras. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem coordinate_tracefree_energy_pair_named
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i)
    (hPs : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (Rc : Fin 3 → Fin 3 → R) (S : R)
    (A : Fin 3 → Fin 3 → R) (U V : R)
    (hΓ : Γ = christ (fun a => ⇑(d a)) g P)
    (hRc : Rc = ricci (fun a => ⇑(d a)) g P)
    (hS : S = scal (fun a => ⇑(d a)) g P)
    (hA : A = tracefreeTensor g Rc S)
    (hU : U = tensorSquareNorm P A)
    (hV : V = tensorGradientSquare d Γ P A)
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {C : ℝ} (hC : 0 ≤ C) (hRcB : ∀ i j, |φ (Rc i j)| ≤ C)
    (hSB : |φ S| ≤ C) (hAB : ∀ i j, |φ (A i j)| ≤ C) :
    φ (dt U) ≤ φ (scalarLap d Γ P U) - 2*φ V + 900*C*φ U ∧
      φ (dt V) ≤ φ (scalarLap d Γ P V) + 800000*C*φ V := by
  subst Γ Rc S A U V
  exact coordinate_tracefree_energy_pair d dt hd hdt g P hg hPs hgP hPg hflow φ hg0 hP0
    hC hRcB hSB hAB

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
