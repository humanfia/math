import Submission.Lib.K4ModelReduction.ProjectionSmoothing

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-!
An intercept-density ceiling persists jointly with the full slope after
evaluation at a fixed time. This is the conditional density argument in
the three initial density inequalities of Theorem 2.17.
-/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory
open scoped ENNReal

/-- A translation depending measurably on the first coordinate preserves
its product with planar volume. Thus it preserves a domination by that
product, with the same density constant. -/
theorem sheared_product_density_bound
    {X : Type*} [MeasurableSpace X] (σ : Measure X) [SFinite σ]
    (β : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite β] (C : ℝ≥0∞)
    (hβ : β ≤ C • volume) (g : X → EuclideanSpace ℝ (Fin 2)) (hg : Measurable g) :
    (σ.prod β).map (fun p => (p.1, p.2 + g p.1)) ≤ C • σ.prod volume := by
  have hmeas : Measurable (fun p : X × EuclideanSpace ℝ (Fin 2) =>
      (p.1, p.2 + g p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  have hpres : MeasurePreserving (fun p : X × EuclideanSpace ℝ (Fin 2) =>
      (p.1, p.2 + g p.1)) (σ.prod volume) (σ.prod volume) :=
    (MeasurePreserving.id σ).skew_product
      (measurable_snd.add (hg.comp measurable_fst))
      (Filter.Eventually.of_forall fun x => (measurePreserving_add_right volume (g x)).map_eq)
  have hprod : σ.prod β ≤ σ.prod (C • volume) := Measure.prod_mono le_rfl hβ
  have hmap := Measure.map_mono hprod hmeas
  rw [Measure.prod_smul_right, Measure.map_smul _ hmeas.aemeasurable, hpres.map_eq] at hmap
  exact hmap

/-- The evaluated planar position and the complete slope have a joint
density bounded by the intercept ceiling, relative to the original slope
law times planar volume. No conditioning on successful times is used. -/
theorem smoothed_component_joint_density
    (b s : EuclideanSpace ℝ (Fin 3)) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ((coefficientBallLaw b δ).prod (coefficientBallLaw s δ)).map
        (fun l => (l.2, baseProjection l.1 + t • baseProjection l.2)) ≤
      ENNReal.ofReal (24 / (Real.pi * δ ^ 2)) •
        (coefficientBallLaw s δ).prod volume := by
  have : IsProbabilityMeasure (coefficientBallLaw b δ) :=
    coefficientBallLaw_isProbabilityMeasure _ hδ
  have : IsProbabilityMeasure (coefficientBallLaw s δ) :=
    coefficientBallLaw_isProbabilityMeasure _ hδ
  have hproj :
      ((coefficientBallLaw b δ).prod (coefficientBallLaw s δ)).map
          (fun l => (l.2, baseProjection l.1)) =
        (coefficientBallLaw s δ).prod ((coefficientBallLaw b δ).map baseProjection) := by
    calc
      _ = (((coefficientBallLaw b δ).prod (coefficientBallLaw s δ)).map Prod.swap).map
          (Prod.map id baseProjection) := by
        rw [Measure.map_map (measurable_id.prodMap baseProjection_measurable) measurable_swap]
        rfl
      _ = ((coefficientBallLaw s δ).prod (coefficientBallLaw b δ)).map
          (Prod.map id baseProjection) := by rw [Measure.prod_swap]
      _ = _ := by
        rw [← Measure.map_prod_map _ _ measurable_id baseProjection_measurable, Measure.map_id]
  have hmeas : Measurable (fun l : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (l.2, baseProjection l.1)) :=
    measurable_snd.prodMk (baseProjection_measurable.comp measurable_fst)
  have hg : Measurable (fun s : EuclideanSpace ℝ (Fin 3) => t • baseProjection s) :=
    baseProjection_measurable.const_smul t
  have hbound := sheared_product_density_bound (coefficientBallLaw s δ)
    ((coefficientBallLaw b δ).map baseProjection) _ (coefficientBallLaw_base_bound b hδ) _ hg
  have hshear : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
      (p.1, p.2 + t • baseProjection p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  rw [← hproj, Measure.map_map hshear hmeas] at hbound
  exact hbound

/-- The same joint ceiling holds for the entire indexed mixture, with its
full original slope marginal. Mixture weights are never conditioned on
successful incidence events. -/
theorem smoothed_trajectory_joint_density {n : ℕ}
    (b s : Fin n → EuclideanSpace ℝ (Fin 3)) {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (t : ℝ) :
    (smoothedTrajectoryLaw b s δ).map
        (fun l => (l.2, baseProjection l.1 + t • baseProjection l.2)) ≤
      ENNReal.ofReal (24 / (Real.pi * δ ^ 2)) •
        (smoothedSlopeLaw s δ).prod volume := by
  have : ∀ i, IsProbabilityMeasure (coefficientBallLaw (b i) δ) :=
    fun _ => coefficientBallLaw_isProbabilityMeasure _ hδ
  have : ∀ i, IsProbabilityMeasure (coefficientBallLaw (s i) δ) :=
    fun _ => coefficientBallLaw_isProbabilityMeasure _ hδ
  have hsnd (i : Fin n) :
      ((coefficientBallLaw (b i) δ).prod (coefficientBallLaw (s i) δ)).map Prod.snd =
        coefficientBallLaw (s i) δ := measurePreserving_snd.map_eq
  have hmixture : smoothedSlopeLaw s δ = (n : ℝ≥0∞)⁻¹ •
      ∑ i, coefficientBallLaw (s i) δ := by
    rw [← smoothedTrajectoryLaw_slope b s hn hδ, smoothedTrajectoryLaw,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_finset_sum' measurable_snd.aemeasurable]
    simp_rw [hsnd]
  have hsumprod : (∑ i, coefficientBallLaw (s i) δ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ∑ i, (coefficientBallLaw (s i) δ).prod volume := by
    rw [← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype]
  have hF : Measurable (fun l : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (l.2, baseProjection l.1 + t • baseProjection l.2)) :=
    measurable_snd.prodMk ((baseProjection_measurable.comp measurable_fst).add
      ((baseProjection_measurable.comp measurable_snd).const_smul t))
  rw [smoothedTrajectoryLaw, Measure.map_smul _ hF.aemeasurable,
    Measure.map_finset_sum' hF.aemeasurable, hmixture, Measure.prod_smul_left, hsumprod]
  apply Measure.le_iff.2
  intro A hA
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  calc
    (n : ℝ≥0∞)⁻¹ * (∑ i, (((coefficientBallLaw (b i) δ).prod (coefficientBallLaw (s i) δ)).map
        (fun l => (l.2, baseProjection l.1 + t • baseProjection l.2))) A) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (24 / (Real.pi * δ ^ 2)) *
          ((coefficientBallLaw (s i) δ).prod volume) A := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun i _ => smoothed_component_joint_density (b i) (s i) hδ t A
    _ = _ := by rw [← Finset.mul_sum]; ring

end Submission.Lib.K4ModelReduction
