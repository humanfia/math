/- Generalized from this LOT, obligation o044, session x0159, commit e5fc162cb12d,
   file Submission/Lib/BR3PacketScore/UniformContributor.lean.
   Original attribution: Adapted from here:o044; finite packet-score calculus
   of Sections 9-10, developed by x0159 on o044 branch x0159. -/

import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
A weighted contributor extension. The original observation and every existing
stochastic label are retained. The contributor is chosen using a kernel that
depends only on the coarse observation.
-/

set_option linter.unusedSectionVars false

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical

variable {O I Z : Type*} [Fintype O] [Fintype I] [Fintype Z]

/-- Adjoin a contributor, with weights depending only on a coarse query. -/
noncomputable def weightedLaw (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (x : O × I) : ℝ := p x.1 * w (query x.1) x.2 / ∑ i, w (query x.1) i

theorem weightedLaw_nonneg (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hw : ∀ z i, 0 ≤ w z i) (x : O × I) :
    0 ≤ weightedLaw p query w x :=
  div_nonneg (mul_nonneg (hp x.1) (hw _ _)) (Finset.sum_nonneg fun i _ => hw _ i)

theorem weightedLaw_row (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hden : ∀ o, 0 < p o → 0 < ∑ i, w (query o) i)
    (o : O) : (∑ i, weightedLaw p query w (o, i)) = p o := by
  by_cases ho : p o = 0
  · simp [weightedLaw, ho]
  · have hd := hden o (lt_of_le_of_ne (hp o) (Ne.symm ho))
    simp only [weightedLaw, ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ (p o) hd.ne'

theorem weightedLaw_sum (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hsum : ∑ o, p o = 1)
    (hden : ∀ o, 0 < p o → 0 < ∑ i, w (query o) i) :
    (∑ x, weightedLaw p query w x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [weightedLaw_row p query w hp hden]
  exact hsum

theorem weightedLaw_expectation (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hden : ∀ o, 0 < p o → 0 < ∑ i, w (query o) i)
    (f : O → ℝ) :
    (∑ x, weightedLaw p query w x * f x.1) = ∑ o, p o * f o := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, weightedLaw_row p query w hp hden]

theorem weightedLaw_support (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hw : ∀ z i, 0 ≤ w z i)
    (hden : ∀ o, 0 < p o → 0 < ∑ i, w (query o) i)
    (x : O × I) (hx : 0 < weightedLaw p query w x) :
    0 < p x.1 ∧ 0 < w (query x.1) x.2 ∧ 0 < ∑ i, w (query x.1) i := by
  have hp' : 0 < p x.1 := by
    by_contra hn
    have hz : p x.1 = 0 := le_antisymm (not_lt.mp hn) (hp x.1)
    simp [weightedLaw, hz] at hx
  have hw' : 0 < w (query x.1) x.2 := by
    by_contra hn
    have hz : w (query x.1) x.2 = 0 := le_antisymm (not_lt.mp hn) (hw _ _)
    simp [weightedLaw, hz] at hx
  exact ⟨hp', hw', hden _ hp'⟩

theorem weightedLaw_query_joint (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (z : Z) (i : I) :
    (∑ o, if query o = z then weightedLaw p query w (o, i) else 0) =
      fiberMass p query z * w z i / ∑ j, w z j := by
  simp only [fiberMass, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o _
  by_cases ho : query o = z <;> simp [weightedLaw, ho]

section Measures

variable [MeasurableSpace O] [MeasurableSpace I] [MeasurableSpace Z]
  [MeasurableSingletonClass O] [MeasurableSingletonClass I] [MeasurableSingletonClass Z]

theorem tableMeasure_weightedLaw_map_fst (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hw : ∀ z i, 0 ≤ w z i)
    (hden : ∀ o, 0 < p o → 0 < ∑ i, w (query o) i) :
    (tableMeasure (weightedLaw p query w)).map Prod.fst = tableMeasure p := by
  apply Measure.ext_of_singleton
  intro o
  rw [Measure.map_apply measurable_fst (MeasurableSet.singleton o),
    tableMeasure_apply _ (weightedLaw_nonneg p query w hp hw), tableMeasure_apply p hp]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [Finset.sum_eq_single o]
  · simp only [ite_true, weightedLaw_row p query w hp hden]
    simp
  · intro o' _ ho'
    simp [ho']
  · simp

theorem entropy_weightedLaw_fst {S : Type*} [MeasurableSpace S]
    (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hw : ∀ z i, 0 ≤ w z i)
    (hden : ∀ o, 0 < p o → 0 < ∑ i, w (query o) i)
    (X : O → S) (hX : Measurable X) :
    entropy (tableMeasure (weightedLaw p query w)) (fun x => X x.1) =
      entropy (tableMeasure p) X := by
  unfold entropy
  rw [show (fun x : O × I => X x.1) = X ∘ Prod.fst from rfl,
    ← Measure.map_map hX measurable_fst, tableMeasure_weightedLaw_map_fst p query w hp hw hden]

/-- The two conditional entropies have the same exact logarithmic cost. -/
theorem weightedLaw_conditional (p : O → ℝ) (query : O → Z) (w : Z → I → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hsum : ∑ o, p o = 1) (hw : ∀ z i, 0 ≤ w z i)
    (hden : ∀ o, 0 < p o → 0 < ∑ i, w (query o) i) :
    let ν := weightedLaw p query w
    let cost := ∑ x, ν x * (Real.log (∑ i, w (query x.1) i) - Real.log (w (query x.1) x.2))
    conditional (tableMeasure ν) (fun x => x.2) (fun x => query x.1) = cost ∧
    conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1) = cost := by
  classical
  dsimp only
  let ν := weightedLaw p query w
  have hν : ∀ x, 0 ≤ ν x := weightedLaw_nonneg p query w hp hw
  have hνsum : ∑ x, ν x = 1 := weightedLaw_sum p query w hp hsum hden
  have hfibQ (z : Z) : fiberMass ν (fun x => query x.1) z = fiberMass p query z := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro o _
    split_ifs
    · exact weightedLaw_row p query w hp hden o
    · simp
  have hfibIQ (i : I) (z : Z) :
      fiberMass ν (fun x => (x.2, query x.1)) (i, z) =
        fiberMass p query z * w z i / ∑ j, w z j := by
    rw [← weightedLaw_query_joint p query w z i]
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro o _
    rw [Finset.sum_eq_single i]
    · simp only [Prod.mk.injEq, true_and]
      rfl
    · intro i' _ hi'
      simp [Prod.mk.injEq, hi']
    · simp
  have hfibO (o : O) : fiberMass ν Prod.fst o = p o := by
    unfold fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
    · simpa only [ite_true] using weightedLaw_row p query w hp hden o
    · intro o' _ ho'
      simp [ho']
    · simp
  have hfibIO (i : I) (o : O) :
      fiberMass ν (fun x => (x.2, x.1)) (i, o) = ν (o, i) := by
    unfold fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [hi']
      · simp
    · intro o' _ ho'
      apply Finset.sum_eq_zero
      intro i' _
      simp [ho']
    · simp
  refine ⟨?_, ?_⟩
  · rw [conditional_table_eq_sum ν hν hνsum]
    apply Finset.sum_congr rfl
    intro x _
    rcases (hν x).eq_or_lt with h0 | hx
    · change ν x * _ = ν x * _
      simp only [← h0, zero_mul]
    · obtain ⟨hpx, hwx, hdx⟩ := weightedLaw_support p query w hp hw hden x hx
      have hQ : 0 < fiberMass p query (query x.1) := fiber_mass_pos p hp query x.1 hpx
      rw [hfibQ, hfibIQ, Real.log_div (mul_pos hQ hwx).ne' hdx.ne',
        Real.log_mul hQ.ne' hwx.ne']
      ring
  · rw [conditional_table_eq_sum ν hν hνsum]
    apply Finset.sum_congr rfl
    intro x _
    rcases (hν x).eq_or_lt with h0 | hx
    · change ν x * _ = ν x * _
      simp only [← h0, zero_mul]
    · obtain ⟨hpx, hwx, hdx⟩ := weightedLaw_support p query w hp hw hden x hx
      rw [hfibO, hfibIO]
      change ν x * (Real.log (p x.1) - Real.log
        (p x.1 * w (query x.1) x.2 / ∑ i, w (query x.1) i)) = _
      rw [Real.log_div (mul_pos hpx hwx).ne' hdx.ne', Real.log_mul hpx.ne' hwx.ne']
      ring

end Measures

end Submission.Obl.br3_packet_preliminary_rate
