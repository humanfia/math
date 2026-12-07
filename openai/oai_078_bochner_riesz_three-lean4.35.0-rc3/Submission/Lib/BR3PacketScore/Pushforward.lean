/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketFinite.Information

/-!
# Pushing table measures forward

For a finite table `q` on `Ω` and a map `φ : Ω → Ω'`, the image of the table
measure is the table measure of the pushed-forward table, and entropies and
conditional entropies of labels that factor through `φ` may be computed on the
image.  This moves the contributor/aperture entropies of an extended law (for
instance the uniform candidate extension) to its `(T, D)` marginal, where the
positive-transport score (`transportScore_eq_entropy`) applies.
-/

open MeasureTheory Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketScore

variable {Ω Ω' S U : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [MeasurableSpace U]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ω']

/-- The pushed-forward table. -/
def pushTable (q : Ω → ℝ) (φ : Ω → Ω') (y : Ω') : ℝ :=
  ∑ x, if φ x = y then q x else 0

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω]
  [MeasurableSingletonClass Ω'] [MeasurableSpace S] [MeasurableSpace U] in
theorem pushTable_nonneg {q : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) (φ : Ω → Ω') (y : Ω') :
    0 ≤ pushTable q φ y :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hq x]

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω]
  [MeasurableSingletonClass Ω'] [MeasurableSpace S] [MeasurableSpace U] in
theorem pushTable_sum (q : Ω → ℝ) (φ : Ω → Ω') : ∑ y, pushTable q φ y = ∑ x, q x := by
  unfold pushTable
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  simp

/-- **The image of a table measure is the table measure of the image table.** -/
theorem tableMeasure_map (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (φ : Ω → Ω') :
    (tableMeasure q).map φ = tableMeasure (pushTable q φ) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton y),
    tableMeasure_apply q hq, tableMeasure_apply _ (pushTable_nonneg hq φ)]
  congr 1
  rw [Finset.sum_eq_single y]
  · rw [if_pos (Set.mem_singleton y)]
    unfold pushTable
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : φ x = y
    · rw [if_pos (by simpa [Set.mem_preimage] using h), if_pos h]
    · rw [if_neg (by simpa [Set.mem_preimage] using h), if_neg h]
  · intro b _ hb
    rw [if_neg (Set.mem_singleton_iff.not.mpr hb)]
  · simp

/-- Entropy of a label factoring through `φ` is computed on the image table. -/
theorem entropy_comp_push (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (φ : Ω → Ω') (X : Ω' → S)
    (hX : Measurable X) :
    entropy (tableMeasure q) (fun x => X (φ x)) = entropy (tableMeasure (pushTable q φ)) X := by
  unfold entropy
  rw [show (fun x => X (φ x)) = X ∘ φ from rfl, ← Measure.map_map hX Measurable.of_discrete,
    tableMeasure_map q hq φ]

/-- Conditional entropy of labels factoring through `φ` is computed on the image table. -/
theorem conditional_comp_push (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (φ : Ω → Ω') (X : Ω' → S)
    (Y : Ω' → U) (hX : Measurable X) (hY : Measurable Y) :
    conditional (tableMeasure q) (fun x => X (φ x)) (fun x => Y (φ x)) =
      conditional (tableMeasure (pushTable q φ)) X Y := by
  unfold conditional
  rw [entropy_comp_push q hq φ (fun y => (X y, Y y)) (hX.prodMk hY),
    entropy_comp_push q hq φ Y hY]

end Submission.Lib.BR3PacketScore
