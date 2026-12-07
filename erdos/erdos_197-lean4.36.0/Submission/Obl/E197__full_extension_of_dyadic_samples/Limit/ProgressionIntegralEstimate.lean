module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCounts
public import Mathlib.MeasureTheory.Integral.Prod

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionIntegralEstimate.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set

namespace Erdos197

variable {X : Type*} [MeasurableSpace X] {base : Measure X} [SFinite base]

private theorem abs_integral_mul_mul_le {first middle : X → ℝ}
    (hfirst : Integrable first base) (hmiddle : Integrable middle base)
    {last : X × X → ℝ} (hlast : Measurable last) (hbound : ∀ pair, ‖last pair‖ ≤ 1) :
    |∫ pair, first pair.1 * middle pair.2 * last pair ∂base.prod base| ≤
      (∫ entry, ‖first entry‖ ∂base) * (∫ entry, ‖middle entry‖ ∂base) := by
  rw [← integral_prod_mul]
  have hdom := hfirst.norm.mul_prod hmiddle.norm
  have hle : ∀ pair : X × X, ‖first pair.1 * middle pair.2 * last pair‖ ≤
      ‖first pair.1‖ * ‖middle pair.2‖ := by
    intro pair
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (hbound pair)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <| integral_mono_ae
    (hdom.mono' ((hfirst.mul_prod hmiddle).aestronglyMeasurable.mul
      hlast.aestronglyMeasurable) (ae_of_all _ hle)).norm hdom (ae_of_all _ hle)

theorem abs_integral_sub_progressionReflection_le [AddCommGroup X] [MeasurableAdd₂ X]
    [MeasurableNeg X] (first middle last firstApprox middleApprox lastApprox : X → ℝ)
    (hmeas : ∀ weight ∈ ({first, middle, last, firstApprox, middleApprox, lastApprox} :
      Set (X → ℝ)), Measurable weight)
    (hint : ∀ weight ∈ ({first, middle, last, firstApprox, middleApprox, lastApprox} :
      Set (X → ℝ)), Integrable weight base)
    (hbound : ∀ weight ∈ ({first, middle, last, firstApprox, middleApprox, lastApprox} :
      Set (X → ℝ)), ∀ entry, ‖weight entry‖ ≤ 1)
    (hpreserve : ∀ᵐ middleEntry ∂base,
      MeasurePreserving (fun firstEntry ↦ progressionReflection firstEntry middleEntry)
        base base) :
    |(∫ pair, first pair.1 * middle pair.2 * last (progressionReflection pair.1 pair.2)
        ∂base.prod base) -
      (∫ pair, firstApprox pair.1 * middleApprox pair.2 *
        lastApprox (progressionReflection pair.1 pair.2) ∂base.prod base)| ≤
      (∫ entry, ‖first entry - firstApprox entry‖ ∂base) * (∫ entry, ‖middle entry‖ ∂base) +
      (∫ entry, ‖firstApprox entry‖ ∂base) * (∫ entry, ‖middle entry - middleApprox entry‖ ∂base) +
      (∫ entry, ‖last entry - lastApprox entry‖ ∂base) * (∫ entry, ‖middleApprox entry‖ ∂base) := by
  let reflect : X × X → X := fun pair ↦ progressionReflection pair.1 pair.2
  have hreflect : Measurable reflect := by
    dsimp only [reflect, progressionReflection]
    fun_prop
  have hmap : MeasurePreserving (fun pair ↦ (reflect pair, pair.2))
      (base.prod base) (base.prod base) := by
    have hskew := (MeasurePreserving.id base).skew_product
      (g := fun middleEntry firstEntry ↦ reflect (firstEntry, middleEntry))
      (hreflect.comp measurable_swap) (hpreserve.mono fun _ hmiddle ↦ hmiddle.map_eq)
    exact Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap)
  have hfirst : Integrable first base := hint _ (by simp)
  have hmiddle : Integrable middle base := hint _ (by simp)
  have hlast : Integrable last base := hint _ (by simp)
  have hfirstApprox : Integrable firstApprox base := hint _ (by simp)
  have hmiddleApprox : Integrable middleApprox base := hint _ (by simp)
  have hlastApprox : Integrable lastApprox base := hint _ (by simp)
  have hlastMeas := (hmeas last (by simp)).comp hreflect
  have hlastBound : ∀ pair, ‖last (reflect pair)‖ ≤ 1 := fun pair ↦ hbound _ (by simp) _
  let diffFirst := fun pair : X × X ↦
    (first pair.1 - firstApprox pair.1) * middle pair.2 * last (reflect pair)
  let diffMiddle := fun pair : X × X ↦
    firstApprox pair.1 * (middle pair.2 - middleApprox pair.2) * last (reflect pair)
  let diffLast := fun pair : X × X ↦
    (last pair.1 - lastApprox pair.1) * middleApprox pair.2 * firstApprox (reflect pair)
  have hdFirst : Integrable diffFirst (base.prod base) :=
    ((hfirst.sub hfirstApprox).mul_prod hmiddle).mul_bdd
      hlastMeas.aestronglyMeasurable (ae_of_all _ hlastBound)
  have hdMiddle : Integrable diffMiddle (base.prod base) :=
    (hfirstApprox.mul_prod (hmiddle.sub hmiddleApprox)).mul_bdd
      hlastMeas.aestronglyMeasurable (ae_of_all _ hlastBound)
  have hdLast : Integrable diffLast (base.prod base) :=
    ((hlast.sub hlastApprox).mul_prod hmiddleApprox).mul_bdd
      ((hmeas firstApprox (by simp)).comp hreflect).aestronglyMeasurable
      (ae_of_all _ fun pair ↦ hbound _ (by simp) (reflect pair))
  have hcompose : Integrable (fun pair ↦ diffLast (reflect pair, pair.2)) (base.prod base) :=
    hmap.integrable_comp_of_integrable hdLast
  have hfinal : Integrable (fun pair ↦ firstApprox pair.1 * middleApprox pair.2 *
      lastApprox (reflect pair)) (base.prod base) :=
    (hfirstApprox.mul_prod hmiddleApprox).mul_bdd
      ((hmeas lastApprox (by simp)).comp hreflect).aestronglyMeasurable
      (ae_of_all _ fun pair ↦ hbound lastApprox (by simp) (reflect pair))
  have hinitial : Integrable (fun pair ↦ first pair.1 * middle pair.2 * last (reflect pair))
      (base.prod base) :=
    (hfirst.mul_prod hmiddle).mul_bdd hlastMeas.aestronglyMeasurable (ae_of_all _ hlastBound)
  have hdiff : (fun pair : X × X ↦ first pair.1 * middle pair.2 * last (reflect pair) -
      firstApprox pair.1 * middleApprox pair.2 * lastApprox (reflect pair)) =
      fun pair ↦ (diffFirst pair + diffMiddle pair) + diffLast (reflect pair, pair.2) := by
    funext pair
    dsimp only [diffFirst, diffMiddle, diffLast]
    have hinv : reflect (reflect pair, pair.2) = pair.1 := by
      dsimp only [reflect, progressionReflection]
      exact sub_sub_cancel _ _
    rw [hinv]
    ring
  have hchange : (∫ pair, diffLast (reflect pair, pair.2) ∂base.prod base) =
      ∫ pair, diffLast pair ∂base.prod base := by
    rw [← integral_map hmap.measurable.aemeasurable
      (hmap.map_eq.symm ▸ hdLast.aestronglyMeasurable), hmap.map_eq]
  change |(∫ pair, first pair.1 * middle pair.2 * last (reflect pair) ∂base.prod base) -
    (∫ pair, firstApprox pair.1 * middleApprox pair.2 * lastApprox (reflect pair)
      ∂base.prod base)| ≤ _
  have hsum := integral_add (hdFirst.add hdMiddle) hcompose
  simp only [Pi.add_apply] at hsum
  rw [← integral_sub hinitial hfinal, hdiff, hsum, integral_add hdFirst hdMiddle, hchange]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · exact abs_integral_mul_mul_le (hfirst.sub hfirstApprox) hmiddle hlastMeas hlastBound
  · exact abs_integral_mul_mul_le hfirstApprox (hmiddle.sub hmiddleApprox) hlastMeas hlastBound
  · exact abs_integral_mul_mul_le (hlast.sub hlastApprox) hmiddleApprox
      ((hmeas firstApprox (by simp)).comp hreflect) (fun pair ↦ hbound _ (by simp) (reflect pair))

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
