/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.Linarith

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace Submission.Lib.K4PolynomialNorming

/-- An original almost-sure velocity coding error transfers all prepared
pencil caps to the coded directions. The pencil family can be uncountable:
the original cap is almost sure before the universal pencil quantifier. -/
theorem stationary_coded_pencil_caps_of_velocity_approx {X C E ι : Type*}
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C] [Countable C]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure X) [IsProbabilityMeasure P]
    (S : Kernel X X) [IsMarkovKernel S] (hS : S ∘ₘ P = P)
    (actual : X → E) (hactual : Measurable actual)
    (code : X → C) (hcode : Measurable code) (v : C → E)
    (r τ : ℝ) (W : ι → Set E) (p : ι → ENNReal)
    (happrox : ∀ᵐ y ∂P, dist (actual y) (v (code y)) ≤ τ)
    (hthin : ∀ᵐ x ∂P, ∀ i,
      (S x).map actual {y | Metric.infDist y (W i) < r+τ} ≤ p i) :
    ∀ᵐ x ∂P, ∀ i,
      (S x).map code {c | Metric.infDist (v c) (W i) < r} ≤ p i := by
  have hnext : ∀ᵐ x ∂P, ∀ᵐ y ∂S x, dist (actual y) (v (code y)) ≤ τ := by
    apply Measure.ae_ae_of_ae_comp
    rw [hS]
    exact happrox
  filter_upwards [hthin,hnext] with x hx he
  intro i
  have hA : MeasurableSet {c : C | Metric.infDist (v c) (W i) < r} :=
    measurableSet_lt ((Metric.continuous_infDist_pt (W i)).measurable.comp
      (measurable_of_countable v)) measurable_const
  have hB : MeasurableSet {y : E | Metric.infDist y (W i) < r+τ} :=
    measurableSet_lt (Metric.continuous_infDist_pt (W i)).measurable measurable_const
  calc
    _ = (S x) {y | Metric.infDist (v (code y)) (W i) < r} :=
      Measure.map_apply hcode hA
    _ ≤ (S x) {y | Metric.infDist (actual y) (W i) < r+τ} := by
      apply measure_mono_ae
      filter_upwards [he] with y hy
      intro hc
      have hdist := Metric.infDist_le_infDist_add_dist
        (x := actual y) (y := v (code y)) (s := W i)
      linarith
    _ = (S x).map actual {y | Metric.infDist y (W i) < r+τ} :=
      (Measure.map_apply hactual hB).symm
    _ ≤ p i := hx i

end Submission.Lib.K4PolynomialNorming
