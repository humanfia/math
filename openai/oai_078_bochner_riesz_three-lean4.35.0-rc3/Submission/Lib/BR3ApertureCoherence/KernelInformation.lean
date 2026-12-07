/-
Adapted from: here:o063
Finite information and kernel comparisons for aperture coherence.
Written in this workspace; no angular geometry or saturated path is asserted.
-/

import Submission.Lib.BR3RootSupremum
import Submission.Lib.BR3PacketFinite.InformationRepayment

namespace Submission.Lib.BR3ApertureCoherence

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3RootSupremum

/-- The explicitly adjoined kernel is conditionally independent of every
retained old observation, given its prescribed base, including zero rows. -/
theorem adjoinedKernelLaw_information_zero {O B D X : Type*}
    [Fintype O] [Fintype B] [Fintype D] [Fintype X]
    [DecidableEq B]
    [MeasurableSpace O] [MeasurableSpace B] [MeasurableSpace D] [MeasurableSpace X]
    [MeasurableSingletonClass O] [MeasurableSingletonClass B]
    [MeasurableSingletonClass D] [MeasurableSingletonClass X]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ) (old : O → X)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hpsum : ∑ o, p o = 1) (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) :
    information (tableMeasure (fun z : O × D => adjoinedKernelLaw p base q z.1 z.2))
      (fun z => old z.1) Prod.snd (fun z => base z.1) = 0 := by
  classical
  let R (z : O × D) : ℝ := adjoinedKernelLaw p base q z.1 z.2
  have hmass (b : B) : Submission.Lib.BR3Transport.fiberMass p base b = fiberMass p base b := by
    unfold Submission.Lib.BR3Transport.fiberMass fiberMass
    apply sum_congr rfl
    intro o _
    by_cases hb : base o = b <;> simp [hb]
  have hrowT (b : B) : (∑ d, q b d) = Submission.Lib.BR3Transport.fiberMass p base b :=
    (hrow b).trans (hmass b).symm
  have hs := adjoinedKernelLaw_spec p base q hp hq hrowT
  have hR (z : O × D) : 0 ≤ R z := hs.1 z.1 z.2
  have hRsum : (∑ z, R z) = 1 := by
    rw [Fintype.sum_prod_type]
    change (∑ o, ∑ d, adjoinedKernelLaw p base q o d) = 1
    simp_rw [hs.2.1]
    exact hpsum
  have hbase (b : B) : fiberMass R (fun z => base z.1) b = fiberMass p base b := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro o _
    by_cases hb : base o = b
    · simp only [hb, ite_true]
      exact hs.2.1 o
    · simp only [hb, ite_false, sum_const_zero]
  have hleft (x : X) (b : B) :
      fiberMass R (fun z => (old z.1, base z.1)) (x, b) =
        ∑ o, if old o = x ∧ base o = b then p o else 0 := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    apply sum_congr rfl
    intro o _
    by_cases hb : old o = x ∧ base o = b
    · simp only [hb]
      exact hs.2.1 o
    · simp only [hb, ite_false, sum_const_zero]
  have hright (d : D) (b : B) :
      fiberMass R (fun z => (z.2, base z.1)) (d, b) = q b d := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    have hc (o : O) : (∑ e, if e = d ∧ base o = b then R (o, e) else 0) =
        if base o = b then R (o, d) else 0 := by
      by_cases hb : base o = b <;> simp [hb]
    simp_rw [hc]
    exact hs.2.2.1 b d
  have htriple (x : X) (d : D) (b : B) :
      fiberMass R (fun z => (old z.1, z.2, base z.1)) (x, d, b) =
        ∑ o, if old o = x ∧ base o = b then R (o, d) else 0 := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    apply sum_congr rfl
    intro o _
    by_cases hx : old o = x <;> by_cases hb : base o = b <;> simp [hx, hb]
  apply information_eq_zero_of_fiber_factorization R hR hRsum
  intro z _
  rw [htriple, hbase, hleft, hright]
  simpa only [hmass] using
    adjoinedKernelLaw_factorization p base q hp hq hrowT old (old z.1) (base z.1) z.2

end Submission.Lib.BR3ApertureCoherence
