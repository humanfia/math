/- Adapted from: here:o009
Original hidden-marginal averaging proofs developed in this workspace. -/

import Submission.Lib.K4MarginalAveraging.MarginalAveraging
import Submission.Lib.K4MarginalAveraging.ParameterizedAveraging
import Submission.Lib.K4ModelReduction.SupportedAveraging

/-! Rectangular flattening after integration of hidden parameters. -/

namespace Submission.Lib.K4MarginalAveraging

open MeasureTheory
open scoped ENNReal
open Submission.Lib.K4ModelReduction

noncomputable def boundedMarginal {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) [IsFiniteMeasure μ] (f : Y → X → ℝ)
    (hf : Measurable (Function.uncurry f))
    (M : ℝ) (hbound : ∀ y x, |f y x| ≤ M) :
    boundedMeasurableFunctions X (M * μ.real Set.univ) := by
  refine ⟨fun x => ∫ y, f y x ∂μ, hf.stronglyMeasurable.integral_prod_left.measurable, ?_⟩
  intro x
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := μ) (Filter.Eventually.of_forall fun y =>
      show ‖f y x‖ ≤ M by simpa only [Real.norm_eq_abs] using hbound y x)

theorem coordinateAverage_boundedMarginal {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {n : ℕ}
    (f : Y → (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable (Function.uncurry f))
    (M : ℝ) (hbound : ∀ y x, |f y x| ≤ M)
    (i : Fin (n + 1)) {ρ : ℝ} (hρ : 0 < ρ) (x : Fin (n + 1) → ℝ) :
    (coordinateAverage i (M * μ.real Set.univ) hρ (boundedMarginal μ f hf M hbound)).val x =
      ∫ y, meshAverage (fun t => f y (Function.update x i t)) ρ (x i) ∂μ := by
  rw [coordinateAverage_eq]
  change meshAverage (fun t => ∫ y, f y (Function.update x i t) ∂μ) ρ (x i) = _
  apply meshAverage_integral μ _ _ M (fun y t => hbound y _) hρ
  have hu : Measurable (fun z : Y × ℝ => Function.update x i z.2) := by
    apply Measurable.of_eval
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using
        (measurable_snd : Measurable (Prod.snd : Y × ℝ → ℝ))
    · simpa only [Function.update_of_ne hji] using
        (measurable_const : Measurable (fun _ : Y × ℝ => x j))
  exact hf.comp (measurable_fst.prodMk hu)

theorem coordinateAverage_marginal_error_le {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {n : ℕ}
    (f : Y → (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable (Function.uncurry f))
    (M : ℝ) (hbound : ∀ y x, |f y x| ≤ M)
    (i : Fin (n + 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    densityL1Distance volume
      (coordinateAverage i (M * μ.real Set.univ) hρ (boundedMarginal μ f hf M hbound)).val
      (boundedMarginal μ f hf M hbound).val ≤
      ∫⁻ z : Y × (Fin (n + 1) → ℝ), ENNReal.ofReal
        |meshAverage (fun t => f z.1 (Function.update z.2 i t)) ρ (z.2 i) - f z.1 z.2|
        ∂μ.prod volume := by
  let F : (Y × (Fin n → ℝ)) → ℝ → ℝ :=
    fun z t => f z.1 ((coordinateSplit i).symm (z.2, t))
  have hF : Measurable (Function.uncurry F) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((coordinateSplit i).symm.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hA : Measurable (fun z : Y × (Fin (n + 1) → ℝ) =>
      meshAverage (fun t => f z.1 (Function.update z.2 i t)) ρ (z.2 i)) := by
    have hh := (meshAverage_measurable F hF hρ).comp
      ((measurable_fst.prodMk
        (measurable_fst.comp ((coordinateSplit i).measurable.comp measurable_snd))).prodMk
        (measurable_snd.comp ((coordinateSplit i).measurable.comp measurable_snd)))
    change Measurable (fun z : Y × (Fin (n + 1) → ℝ) =>
      meshAverage (fun t => f z.1 (i.insertNth t (i.removeNth z.2))) ρ (z.2 i)) at hh
    simpa only [Fin.insertNth_removeNth] using hh
  have hboundA (y : Y) (x : Fin (n + 1) → ℝ) :
      |meshAverage (fun t => f y (Function.update x i t)) ρ (x i)| ≤ M :=
    meshAverage_abs_le _ hρ (fun t => hbound y _) _
  unfold densityL1Distance
  simp only [coordinateAverage_boundedMarginal]
  change (∫⁻ x, ENNReal.ofReal
      |(∫ y, meshAverage (fun t => f y (Function.update x i t)) ρ (x i) ∂μ) -
        ∫ y, f y x ∂μ|) ≤ _
  apply marginal_lintegral_abs_sub_le μ volume
    (fun y x => meshAverage (fun t => f y (Function.update x i t)) ρ (x i)) f hA hf
  · intro x
    exact Integrable.of_bound
      (hA.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using hboundA y x)
  · intro x
    exact Integrable.of_bound hf.of_uncurry_right.stronglyMeasurable.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using hbound y x)

/-- Any uniform raw-coordinate error budget gives an actual rectangular
table approximation of the observation marginal. -/
theorem exists_flattened_marginal {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {n : ℕ}
    (f : Y → (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable (Function.uncurry f))
    (M : ℝ) (hbound : ∀ y x, |f y x| ≤ M) (hnonneg : ∀ y x, 0 ≤ f y x)
    {ρ : ℝ} (hρ : 0 < ρ) (E : ℝ≥0∞)
    (hE : ∀ i : Fin (n + 1),
      (∫⁻ z : Y × (Fin (n + 1) → ℝ), ENNReal.ofReal
        |meshAverage (fun t => f z.1 (Function.update z.2 i t)) ρ (z.2 i) - f z.1 z.2|
        ∂μ.prod volume) ≤ E) :
    ∃ g : boundedMeasurableFunctions (Fin (n + 1) → ℝ) (M * μ.real Set.univ),
      (∀ x, 0 ≤ g.val x) ∧
      (∫⁻ x, ENNReal.ofReal (g.val x)) =
        (∫⁻ x, ENNReal.ofReal (∫ y, f y x ∂μ)) ∧
      (∀ x x', (∀ i, ⌊x i / ρ⌋ = ⌊x' i / ρ⌋) → g.val x = g.val x') ∧
      densityL1Distance volume g.val (fun x => ∫ y, f y x ∂μ) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * E := by
  let m := boundedMarginal μ f hf M hbound
  let L := List.finRange (n + 1)
  have hm : ∀ x, 0 ≤ m.val x := fun x => integral_nonneg fun y => hnonneg y x
  refine ⟨L.foldr (fun i g => coordinateAverage i (M * μ.real Set.univ) hρ g) m,
    coordinate_averaging_nonneg _ hρ L m hm,
    coordinate_averaging_mass _ hρ L m hm, ?_, ?_⟩
  · intro x x' hfloor
    exact coordinate_averaging_same_cell _ hρ L
      (fun i => List.mem_finRange i) m x x' hfloor
  · have hcoord : ∀ i ∈ L,
        densityL1Distance volume
          (coordinateAverage i (M * μ.real Set.univ) hρ m).val m.val ≤ E := by
      intro i _
      exact (coordinateAverage_marginal_error_le μ f hf M hbound i hρ).trans (hE i)
    simpa only [L, List.length_finRange, m, boundedMarginal] using
      coordinate_averaging_error_le _ hρ L m E hcoord

/-- A polynomial sign-table representation is required only on raw
coordinate fibers; integrating hidden parameters may destroy it. -/
theorem exists_polynomial_flattened_marginal {Y ι : Type*}
    [MeasurableSpace Y] [Fintype ι]
    (μ : Measure Y) [IsFiniteMeasure μ] {n : ℕ}
    (f : Y → (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable (Function.uncurry f))
    (M : ℝ) (D : ℕ) (hM : 0 ≤ M)
    (hbound : ∀ y x, |f y x| ≤ M) (hnonneg : ∀ y x, 0 ≤ f y x)
    (S : Fin (n + 1) → Set (Y × (Fin n → ℝ)))
    (hS : ∀ i, MeasurableSet (S i))
    (p : Fin (n + 1) → (Y × (Fin n → ℝ)) → ι → Polynomial ℝ)
    (hsupport : ∀ i z, z ∉ S i → ∀ t, f z.1 (i.insertNth t z.2) = 0)
    (hdepend : ∀ i z, z ∈ S i → ∀ t t',
      (∀ j, (p i z j).eval t ≤ 0 ↔ (p i z j).eval t' ≤ 0) →
        f z.1 (i.insertNth t z.2) = f z.1 (i.insertNth t' z.2))
    (hdegree : ∀ i z, z ∈ S i → ∑ j, (p i z j).natDegree ≤ D)
    (V : ℝ≥0∞) (hV : ∀ i, (μ.prod volume) (S i) ≤ V)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ g : boundedMeasurableFunctions (Fin (n + 1) → ℝ) (M * μ.real Set.univ),
      (∀ x, 0 ≤ g.val x) ∧
      (∫⁻ x, ENNReal.ofReal (g.val x)) =
        (∫⁻ x, ENNReal.ofReal (∫ y, f y x ∂μ)) ∧
      (∀ x x', (∀ i, ⌊x i / ρ⌋ = ⌊x' i / ρ⌋) → g.val x = g.val x') ∧
      densityL1Distance volume g.val (fun x => ∫ y, f y x ∂μ) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * M * (D : ℝ) * ρ) * V) := by
  apply exists_flattened_marginal μ f hf M hbound hnonneg hρ
  intro i
  exact (parameter_coordinate_polynomial_error_le μ f hf M D hM hbound i
    (S i) (hS i) (p i) (hsupport i) (hdepend i) (hdegree i) hρ).trans
      (mul_le_mul_right (hV i) _)

end Submission.Lib.K4MarginalAveraging
