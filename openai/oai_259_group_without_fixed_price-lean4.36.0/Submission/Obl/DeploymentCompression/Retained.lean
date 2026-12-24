import Submission.Obl.DeploymentCompression.Counting
import Submission.Obl.DeploymentCompression.Distance

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools Submission.Lib.DeploymentCore
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] {ν : Measure Z}

/-- Retain the classes that meet `M`, together with every infinite class. -/
theorem exists_retained (A : FixedPrice.Graphing ν) (S : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y)
    {M : Set Z} (hM : MeasurableSet M) : ∃ Y : Set Z,
      MeasurableSet Y ∧ IsInvariant S Y ∧ M ⊆ Y ∧
      (∀ x ∉ Y, {y | S.r x y}.Finite) ∧
      (∫⁻ x in Y, classMass S.r x ∂ν) ≤ ν M := by
  classical
  let W := {x : Z | {y | S.r x y}.Finite}
  have hWm : MeasurableSet W := by
    have hm := measurable_encard_of_enumeration (fun i => (A i).measurableSet_dom)
      (fun i => Partial.measurable (A i)) (fun x y => (hA x y).symm)
    have he : W = {x | {y | S.r x y}.encard ≠ ⊤} := by
      ext x
      exact Set.encard_ne_top_iff.symm
    rw [he]
    exact (hm (measurableSet_singleton ⊤)).compl
  have hW : IsInvariant S W := by
    intro x y hxy
    have he : {z | S.r x z} = {z | S.r y z} := by
      ext z
      exact ⟨fun h => S.trans (S.symm hxy) h, fun h => S.trans hxy h⟩
    change {z | S.r x z}.Finite ↔ {z | S.r y z}.Finite
    rw [he]
  let Y := sat S M ∪ Wᶜ
  have hYm : MeasurableSet Y := (measurableSet_sat A S hA hM).union hWm.compl
  have hY : IsInvariant S Y := by
    intro x y hxy
    exact (sat_congr S M hxy).or (not_congr (hW hxy))
  have hMY : M ⊆ Y := fun x hx => Or.inl (subset_sat S M hx)
  have hfin : ∀ x ∉ Y, {y | S.r x y}.Finite := by
    intro x hx
    by_contra hf
    exact hx (Or.inr hf)
  let B := leastSet S (M ∩ W)
  have hBm : MeasurableSet B := measurableSet_leastSet A S hA (hM.inter hWm)
  have htr : IsPartialTransversal S B := leastSet_partialTransversal S (M ∩ W)
  have hBsub : B ⊆ M ∩ W := leastSet_subset S (M ∩ W)
  have hsat : sat S B = sat S M ∩ W := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨⟨y, (hBsub hy).1, hxy⟩, (hW hxy).mpr (hBsub hy).2⟩
    · rintro ⟨hx, hxW⟩
      apply exists_leastSet S (M ∩ W) x
      · exact hxW.subset (fun y hy => hy.1)
      · obtain ⟨y, hy, hxy⟩ := hx
        exact ⟨y, ⟨hy, (hW hxy).mp hxW⟩, hxy⟩
  have hmass : ∀ x, Y.indicator (classMass S.r) x =
      (sat S B).indicator (classMass S.r) x := by
    intro x
    by_cases hxW : x ∈ W
    · have he : x ∈ Y ↔ x ∈ sat S B := by
        rw [hsat]
        change (x ∈ sat S M ∨ x ∉ W) ↔ x ∈ sat S M ∧ x ∈ W
        simp only [hxW, not_true_eq_false, or_false, and_true]
      simp only [Set.indicator_apply, he]
    · have hz : classMass S.r x = 0 := by
        simp only [classMass, (show {y | S.r x y}.Infinite from hxW).encard_eq,
          ENat.toENNReal_top, ENNReal.inv_top]
      simp only [Set.indicator_apply, hz, ite_self]
  have hcount : (∫⁻ x in sat S B, classMass S.r x ∂ν) = ν B :=
    integral_sat_transversal A S hA hBm htr (fun x hx => (hBsub hx).2)
  refine ⟨Y, hYm, hY, hMY, hfin, ?_⟩
  calc
    (∫⁻ x in Y, classMass S.r x ∂ν) =
        ∫⁻ x in sat S B, classMass S.r x ∂ν := by
      rw [← lintegral_indicator hYm,
        ← lintegral_indicator (measurableSet_sat A S hA hBm)]
      exact lintegral_congr hmass
    _ = ν B := hcount
    _ ≤ ν M := measure_mono (fun x hx => (hBsub hx).1)

end Submission.Obl.DeploymentCompression
