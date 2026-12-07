/-
Adapted from this LOT tree, obligation o149, session x0543, branch x0543,
commit 116caa8c40c3b3895dbac33eec601ae26ee85b2c, file Submission/Obl/br3_forced_root_gap_rate_improvement/MassEntropy.lean.
Earlier attribution, if present, is preserved below.
-/

-- Adapted from this LOT tree, obligation o016, session x0179, commit 3a6df4e43f6c654e9ed7f77af18482a6aa96addc
-- Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/PacketMassEntropy.lean
-- The accepted log-sum and finite-information results are imported below.

import Submission.Lib.BR3PacketScore.ScoreLogSum
import Submission.Lib.BR3PacketFinite.Information

open MeasureTheory Finset
open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.MassEntropy

open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore

variable {O Q : Type*} [Fintype O] [Fintype Q] [DecidableEq Q]
  [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace Q] [MeasurableSingletonClass Q]

/-- Conditional log-sum for the actual current law and actual query. It
uses the accepted finite fiber log-sum, including all zero-probability rows. -/
theorem conditional_log_mass_le (p a : O → ℝ) (query : O → Q) (B : Q → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hpsum : ∑ o, p o = 1) (ha : ∀ o, 0 ≤ a o)
    (hpos : ∀ o, 0 < p o → 0 < a o)
    (hB : ∀ q, ∑ o ∈ univ.filter (fun o => query o=q), a o ≤ B q) :
    conditional (tableMeasure p) id query + ∑ o, p o*Real.log (a o) ≤
      ∑ o, p o*Real.log (B (query o)) := by
  classical
  have hpair (o : O) : fiberMass p (fun v => (id v,query v)) (id o,query o) = p o := by
    unfold fiberMass
    have heq (i : O) : (id i,query i)=(id o,query o) ↔ i=o := by
      simp only [id_eq,Prod.mk.injEq]
      exact ⟨And.left,fun h => ⟨h,congrArg query h⟩⟩
    simp only [heq]
    simp
  have hfib (o : O) : fiberMass p query (query o) = fiberSum univ query p (query o) := by
    simp only [fiberMass,fiberSum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> rfl
  have hg := fiber_log_sum_le univ p a query (fun o _ => hp o) hpsum
    (fun o _ => ha o) (fun o _ => hpos o)
  have hu : (∑ o, p o*Real.log (fiberSum univ query a (query o))) ≤
      ∑ o, p o*Real.log (B (query o)) := by
    apply Finset.sum_le_sum
    intro o ho
    rcases (hp o).eq_or_lt with hz | hpo
    · simp only [← hz,zero_mul,le_refl]
    · apply mul_le_mul_of_nonneg_left _ (hp o)
      apply Real.log_le_log
      · exact (hpos o hpo).trans_le (le_fiberSum (fun o _ => ha o) (mem_univ o))
      · exact hB (query o)
  rw [conditional_table_eq_sum p hp hpsum id query]
  simp_rw [hpair,hfib,mul_sub,Finset.sum_sub_distrib] at *
  linarith

/-- An upper bound on the mass at each positive current row gives its
weighted logarithmic upper bound. No condition is imposed on empty rows. -/
theorem log_mass_le (p a : O → ℝ) (B : O → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hpos : ∀ o, 0 < p o → 0 < a o)
    (hB : ∀ o, 0 < p o → a o ≤ B o) :
    (∑ o, p o*Real.log (a o)) ≤ ∑ o, p o*Real.log (B o) := by
  apply Finset.sum_le_sum
  intro o ho
  rcases (hp o).eq_or_lt with hz | hpo
  · simp only [← hz,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (hpos o hpo) (hB o hpo)) (hp o)

/-- The two numerical coherence mass bounds imply the two exact logarithmic
bounds used in coherent repayment, on the current law and with its actual
candidate count. The query itself is retained as a conditioning variable. -/
theorem coherent_depth_log_bounds (p a : O → ℝ) (query : O → Q) (N : Q → ℕ)
    (hp : ∀ o, 0 ≤ p o) (hpsum : ∑ o, p o=1) (ha : ∀ o, 0 ≤ a o)
    (hpos : ∀ o, 0 < p o → 0 < a o)
    {C e mass dh k theta xi : ℝ} (hC : 0 < C) (he : 0 < e) (hmass : 0 < mass)
    (haggregate : ∀ q, ∑ o ∈ univ.filter (fun o => query o=q), a o ≤
      C*e^(-xi)*(N q : ℝ)*mass)
    (hpointwise : ∀ o, 0 < p o → a o ≤ C*e^(dh-k-2*theta-2*xi)*(N (query o) : ℝ)*mass) :
    let ell := Real.log (1/e)
    let B := ∑ o, p o*Real.log (N (query o) : ℝ)
    let M := ∑ o, p o*Real.log (a o)
    conditional (tableMeasure p) id query + M ≤ B+Real.log mass+xi*ell+Real.log C ∧
      M ≤ B+Real.log mass+(k-dh+2*theta+2*xi)*ell+Real.log C := by
  have hN (o : O) (hpo : 0 < p o) : 0 < (N (query o) : ℝ) := by
    have hn := Nat.cast_nonneg (α := ℝ) (N (query o))
    by_contra hnot
    have hz : (N (query o) : ℝ)=0 := le_antisymm (not_lt.mp hnot) hn
    have hb := hpointwise o hpo
    rw [hz,mul_zero,zero_mul] at hb
    exact (not_le_of_gt (hpos o hpo)) hb
  have hformula (r : ℝ) (o : O) (hpo : 0 < p o) :
      Real.log (C*e^r*(N (query o) : ℝ)*mass) =
        Real.log (N (query o) : ℝ)+Real.log mass-r*Real.log (1/e)+Real.log C := by
    have hepow := Real.rpow_pos_of_pos he r
    rw [Real.log_mul (mul_pos (mul_pos hC hepow) (hN o hpo)).ne' hmass.ne',
      Real.log_mul (mul_pos hC hepow).ne' (hN o hpo).ne',
      Real.log_mul hC.ne' hepow.ne',Real.log_rpow he]
    simp only [one_div,Real.log_inv]
    ring
  have hsum (r : ℝ) : (∑ o, p o*Real.log (C*e^r*(N (query o) : ℝ)*mass)) =
      (∑ o, p o*Real.log (N (query o) : ℝ))+Real.log mass-r*Real.log (1/e)+Real.log C := by
    calc
      _ = ∑ o, (p o*Real.log (N (query o) : ℝ)+
          (Real.log mass-r*Real.log (1/e)+Real.log C)*p o) := by
        apply Finset.sum_congr rfl
        intro o ho
        rcases (hp o).eq_or_lt with hz | hpo
        · simp only [← hz,zero_mul,mul_zero,add_zero]
        · rw [hformula r o hpo]
          ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hpsum];ring
  dsimp only
  constructor
  · have hb := conditional_log_mass_le p a query
      (fun q => C*e^(-xi)*(N q : ℝ)*mass) hp hpsum ha hpos haggregate
    rw [hsum] at hb
    exact hb.trans_eq (by ring)
  · have hb := log_mass_le p a (fun o => C*e^(dh-k-2*theta-2*xi)*(N (query o) : ℝ)*mass)
      hp hpos hpointwise
    rw [hsum] at hb
    exact hb.trans_eq (by ring)

/-- The constant-query specialization is the usual observation entropy. -/
theorem conditional_id_unit (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (hpsum : ∑ o, p o=1) :
    conditional (tableMeasure p) id (fun _ : O => ()) = entropy (tableMeasure p) id := by
  classical
  rw [conditional_table_eq_sum p hp hpsum id (fun _ : O => ()),
    entropy_table_expectation p hp hpsum id]
  simp only [fiberMass,id_eq,Prod.mk.injEq,and_true,ite_true,hpsum,Real.log_one,
    zero_sub,mul_neg,Finset.sum_neg_distrib]

/-- The fixed-query form of the two physical mass-to-entropy inequalities. -/
theorem fixed_query_depth_log_bounds (p a : O → ℝ) (N : ℕ)
    (hp : ∀ o, 0 ≤ p o) (hpsum : ∑ o, p o=1) (ha : ∀ o, 0 ≤ a o)
    (hpos : ∀ o, 0 < p o → 0 < a o)
    {C e mass dh k theta xi : ℝ} (hC : 0 < C) (he : 0 < e) (hmass : 0 < mass)
    (haggregate : ∑ o, a o ≤ C*e^(-xi)*(N : ℝ)*mass)
    (hpointwise : ∀ o, a o ≤ C*e^(dh-k-2*theta-2*xi)*(N : ℝ)*mass) :
    let ell := Real.log (1/e)
    let M := ∑ o, p o*Real.log (a o)
    entropy (tableMeasure p) id + M ≤ Real.log (N : ℝ)+Real.log mass+xi*ell+Real.log C ∧
      M ≤ Real.log (N : ℝ)+Real.log mass+(k-dh+2*theta+2*xi)*ell+Real.log C := by
  have hb := coherent_depth_log_bounds p a (fun _ : O => ()) (fun _ : Unit => N)
    hp hpsum ha hpos hC he hmass (fun q => by cases q;simpa using haggregate)
    (fun o _ => hpointwise o)
  simpa only [conditional_id_unit p hp hpsum,← Finset.sum_mul,hpsum,one_mul] using hb

end Submission.Obl.br3_critical_packet_forced_root_reduction.MassEntropy
