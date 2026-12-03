/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/Uniform.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.Classes
import Submission.Lib.BR3Transport

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical

/-- One precision threshold precedes every coefficient population and cap
menu. Its numerical mass/maximum alphabet is fixed, and its full logarithmic
cost is arbitrarily small. The reference energy is the ORIGINAL population
energy, so the coefficient upper-bin bound is derived, not assumed. -/
theorem exists_uniform_coefficient_classes (C B F W xi delta : ℝ)
    (hC : 1 ≤ C) (hxi : 0 < xi) (hdelta : 0 < delta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      Real.log (Fintype.card (MassIndex F xi × MaximumIndex (B+1) W xi) : ℝ) ≤
        delta*Real.log (1/e) ∧
      ∀ (I K : Type) [DecidableEq I] [DecidableEq K] [Nonempty K]
        (pop : Finset I) (co : I → ℂ),
      let E := ∑ i ∈ pop, ‖co i‖^2
      0 < E → (pop.card : ℝ) ≤ C*e^(-B) →
      (∀ i ∈ pop, e^F*E ≤ ‖co i‖^2) →
      ∀ (menu : MassIndex F xi → Finset K) (cap : MassIndex F xi → K → Finset I)
        (wt : MassIndex F xi → K → ℝ),
      (∀ k, ∀ l ∈ menu k, 0 ≤ wt k l ∧ wt k l ≤ W) →
      (∀ k, ∀ i ∈ massPopulation pop (fun j => ‖co j‖^2) e E F xi k,
        ∃ l ∈ menu k, i ∈ cap k l) →
      Nonempty (NumericalClasses e E F (B+1) W xi pop (fun i => ‖co i‖^2) menu cap wt) := by
  obtain ⟨eCost,heCost,hcost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C:=Real.log (Fintype.card (MassIndex F xi × MaximumIndex (B+1) W xi) : ℝ)) hdelta
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min (1/C) eCost,lt_min (by positivity) heCost,?_⟩
  intro e he hesmall
  have he1 : e < 1 := hesmall.trans_le (min_le_right _ _)
  have heC : e < 1/C := hesmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have heCost : e < min eCost 1 := lt_min
    (hesmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))) he1
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  refine ⟨((div_lt_iff₀ hell).mp (hcost e he heCost)).le,?_⟩
  intro I K _ _ _ pop co E hE hpop hfloor menu cap wt hwt hcover
  have hCe : C ≤ e^(-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, ← one_div]
    apply (le_div_iff₀ he).mpr
    have hh := (lt_div_iff₀ hC0).mp heC
    nlinarith
  have hcount : (pop.card : ℝ) ≤ e^(-(B+1)) := by
    calc
      _ ≤ C*e^(-B) := hpop
      _ ≤ e^(-(1 : ℝ))*e^(-B) :=
        mul_le_mul_of_nonneg_right hCe (Real.rpow_nonneg he.le _)
      _ = _ := by rw [← Real.rpow_add he];congr 1 <;> ring
  apply exists_numerical_classes he he1 hE hxi pop (fun i => ‖co i‖^2) hcount
    (fun i hi => ⟨hfloor i hi,?_⟩) menu cap wt hwt hcover
  exact single_le_sum (s:=pop) (f:=fun j => ‖co j‖^2) (fun j _ => sq_nonneg _) hi

end Submission.Lib.BR3PacketClasses
