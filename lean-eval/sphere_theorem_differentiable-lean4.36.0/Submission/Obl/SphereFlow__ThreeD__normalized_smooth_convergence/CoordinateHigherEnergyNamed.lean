import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateHigherEnergy

/-! Named-coordinate wrapper for the all-order energy inequality. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

set_option maxHeartbeats 800000 in
theorem coordinate_higher_energy_inequality_named
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (Rc : Fin 3 → Fin 3 → R) (S : R)
    (A : Fin 3 × Fin 3 → R) (E : ℕ → R)
    (hΓ : Γ = christ (fun a => ⇑(d a)) g P)
    (hRc : Rc = ricci (fun a => ⇑(d a)) g P)
    (hS : S = scal (fun a => ⇑(d a)) g P)
    (hA : A = Function.uncurry (tracefreeTensor g Rc S))
    (hE : ∀ n, E n = jetSquare d (covTwoConnection Γ) Γ P (prolongedMetric P P) A n)
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {r : ℝ} (hr : 0 < r)
    (hRc0 : ∀ i j, |φ (Rc i j)| ≤ 3/r)
    (hA0 : ∀ i j, |φ (A (i,j))| ≤ 3/r)
    (k : ℕ) (hk : 0 < k) :
    φ (dt (E k)) ≤ φ (scalarLap d Γ P (E k)) - 2*φ (E (k+1)) +
      higherEnergyCost k/r*φ (E k) +
        higherEnergyCost k*r*(∑ p ∈ positiveAntidiagonal k, φ (E p.1)*φ (E p.2)) := by
  have hEn (n : ℕ) : 0 ≤ φ (E n) := by
    rw [hE, jetSquare_eval d (covTwoConnection Γ) Γ P (prolongedMetric P P) A φ hP0
      (prolongedMetric_eval_identity φ P P hP0 hP0)]
    exact arraySqNorm_nonneg _
  have hs := positiveAntidiagonal_sum_nonneg (fun n => φ (E n)) hEn k
  have hcl : higherEnergyLinearCost k ≤ higherEnergyCost k := by
    unfold higherEnergyCost
    linarith [higherEnergySourceCost_nonneg k]
  have hcs : higherEnergySourceCost k ≤ higherEnergyCost k := by
    unfold higherEnergyCost
    linarith [higherEnergyLinearCost_nonneg k]
  have hl := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcl hr.le) (hEn k)
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcs hr.le) hs
  have hraw : φ (dt (E k)) ≤ φ (scalarLap d Γ P (E k)) - 2*φ (E (k+1)) +
      higherEnergyLinearCost k/r*φ (E k) +
        higherEnergySourceCost k*r*(∑ p ∈ positiveAntidiagonal k, φ (E p.1)*φ (E p.2)) := by
    have hEf : E = fun n => jetSquare d (covTwoConnection Γ) Γ P (prolongedMetric P P) A n := funext hE
    subst E A S Rc Γ
    exact coordinate_higher_energy_inequality d dt hd hdt g P hg hP hgP hPg hflow φ hg0 hP0 hr hRc0 hA0 k hk
  linarith only [hraw, hl, hf]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
