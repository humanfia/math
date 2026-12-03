/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/CanonicalGuards.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.Uniform

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators

/-- The canonical cut's individual floor and total energy guard supply
a floor relative to its OWN original coefficient energy. -/
theorem normalized_coefficient_floor {e lam H A C N E a : ℝ}
    (he : 0 < e) (hlam : 0 < lam) (hlamHi : lam ≤ e^(-H)) (hA : 0 ≤ A)
    (hCe : e*C ≤ 1) (henergy : E ≤ C*N^2) (hfloor : lam^(-A)*N^2 ≤ a) :
    e^(H*A+1)*E ≤ a := by
  have hp : e^(H*A) ≤ lam^(-A) := by
    have hh := Real.rpow_le_rpow_of_nonpos hlam hlamHi (neg_nonpos.mpr hA)
    rw [← Real.rpow_mul he.le] at hh
    simpa only [show (-H)*(-A)=H*A by ring] using hh
  calc
    _ ≤ e^(H*A+1)*(C*N^2) :=
      mul_le_mul_of_nonneg_left henergy (Real.rpow_nonneg he.le _)
    _ = e^(H*A)*(e*C)*N^2 := by rw [Real.rpow_add he,Real.rpow_one];ring
    _ ≤ e^(H*A)*N^2 := by
      have hh := mul_le_mul_of_nonneg_left hCe (Real.rpow_nonneg he.le (H*A))
      simpa only [mul_one] using mul_le_mul_of_nonneg_right hh (sq_nonneg N)
    _ ≤ lam^(-A)*N^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg N)
    _ ≤ a := hfloor

/-- A fixed canonical count/energy/floor package produces the complete
mass/greedy partition uniformly. All constants and the numerical alphabet
precede frequency, source population, energy scale and actual cap menus. -/
theorem exists_uniform_canonical_coefficient_classes (Cn Ce H Q A W xi delta : ℝ)
    (hCn : 1 ≤ Cn) (hCe : 1 ≤ Ce) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hxi : 0 < xi) (hdelta : 0 < delta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e lam : ℝ, 0 < e → e < min e0 1 →
      0 < lam → lam ≤ e^(-H) →
      Real.log (Fintype.card (MassIndex (H*A+1) xi × MaximumIndex (H*Q+1) W xi) : ℝ) ≤
        delta*Real.log (1/e) ∧
      ∀ (I K : Type) [DecidableEq I] [DecidableEq K] [Nonempty K]
        (pop : Finset I) (co : I → ℂ) (N : ℝ),
      let E := ∑ i ∈ pop, ‖co i‖^2
      0 < E → (pop.card : ℝ) ≤ Cn*lam^Q → E ≤ Ce*N^2 →
      (∀ i ∈ pop, lam^(-A)*N^2 ≤ ‖co i‖^2) →
      ∀ (menu : MassIndex (H*A+1) xi → Finset K)
        (cap : MassIndex (H*A+1) xi → K → Finset I)
        (wt : MassIndex (H*A+1) xi → K → ℝ),
      (∀ k, ∀ l ∈ menu k, 0 ≤ wt k l ∧ wt k l ≤ W) →
      (∀ k, ∀ i ∈ massPopulation pop (fun j => ‖co j‖^2) e E (H*A+1) xi k,
        ∃ l ∈ menu k, i ∈ cap k l) →
      Nonempty (NumericalClasses e E (H*A+1) (H*Q+1) W xi pop
        (fun i => ‖co i‖^2) menu cap wt) := by
  obtain ⟨eClasses,heClasses,hclasses⟩ := exists_uniform_coefficient_classes
    Cn (H*Q) (H*A+1) W xi delta hCn hxi hdelta
  have hCe0 : 0 < Ce := zero_lt_one.trans_le hCe
  refine ⟨min eClasses (1/Ce),lt_min heClasses (by positivity),?_⟩
  intro e lam he hes hlam hlamHi
  have he1 : e < 1 := hes.trans_le (min_le_right _ _)
  have heClasses : e < min eClasses 1 := lt_min
    (hes.trans_le ((min_le_left _ _).trans (min_le_left _ _))) he1
  have heCe : e*Ce ≤ 1 := ((lt_div_iff₀ hCe0).mp
    (hes.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).le
  obtain ⟨hcost,hconstruct⟩ := hclasses e he heClasses
  refine ⟨hcost,?_⟩
  intro I K _ _ _ pop co N E hE hcount henergy hfloor menu cap wt hwt hcover
  have hpow : lam^Q ≤ e^(-(H*Q)) := by
    have hh := Real.rpow_le_rpow hlam.le hlamHi hQ
    rw [← Real.rpow_mul he.le] at hh
    simpa only [show (-H)*Q= -(H*Q) by ring] using hh
  exact hconstruct I K pop co hE
    (hcount.trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hCn)))
    (fun i hi => normalized_coefficient_floor he hlam hlamHi hA heCe henergy (hfloor i hi))
    menu cap wt hwt hcover

end Submission.Lib.BR3PacketClasses
