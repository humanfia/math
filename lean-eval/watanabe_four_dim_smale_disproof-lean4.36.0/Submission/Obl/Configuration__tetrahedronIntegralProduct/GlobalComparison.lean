import Submission.Obl.Configuration__tetrahedronIntegralProduct.ExteriorFlux
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderCover
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Product

/-!
# The remaining integrals on the four one-vertex ends

The bounded collision charts control the cutoff error on each fixed ball.
After discarding the parameter faces, which have measure zero, the support
outside a sufficiently large ball lies in the four one-vertex end regions.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Sectors Sectors.CylinderSector

noncomputable section
variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

theorem openCylinder_subset_configurations : openCylinder ⊆ cylinderConfigurations :=
  fun _ hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, closed_base_of_open hx.2.1, hx.2.2⟩

theorem measurable_openCylinder : MeasurableSet openCylinder := by
  let D (i : Fin 19) : Set (Coord 19) := {x | x i ∈ Ioo 0 1}
  have hD (i : Fin 19) : MeasurableSet (D i) := measurableSet_Ioo.preimage (measurable_pi_apply i)
  have he : openCylinder = cylinderConfigurations ∩ (D 0 ∩ (D 1 ∩ D 2)) := by
    ext x
    exact ⟨fun hx ↦ ⟨openCylinder_subset_configurations hx, hx.1, hx.2.1.1, hx.2.1.2⟩,
      fun hx ↦ ⟨hx.2.1, ⟨hx.2.2.1, hx.2.2.2⟩, hx.1.2.2⟩⟩
  rw [he]
  exact measurableSet_cylinderConfigurations.inter ((hD 0).inter ((hD 1).inter (hD 2)))

theorem ae_openCylinder : ∀ᵐ x : Coord 19, x ∈ cylinderConfigurations → x ∈ openCylinder := by
  have hn (i : Fin 19) (a : ℝ) : ∀ᵐ x : Coord 19, x i ≠ a := Measure.ae_eval_ne (fun _ : Fin 19 ↦ (volume : Measure ℝ)) i a
  filter_upwards [hn 0 0, hn 0 1, hn 1 0, hn 1 1, hn 2 0, hn 2 1] with x h₀ h₁ h₂ h₃ h₄ h₅
  intro hx
  exact ⟨⟨lt_of_le_of_ne hx.1.1 h₀.symm, lt_of_le_of_ne hx.1.2 h₁⟩,
    ⟨⟨lt_of_le_of_ne hx.2.1.1.1 h₂.symm, lt_of_le_of_ne hx.2.1.1.2 h₃⟩,
     ⟨lt_of_le_of_ne hx.2.1.2.1 h₄.symm, lt_of_le_of_ne hx.2.1.2.2 h₅⟩⟩, hx.2.2⟩

def boundedRegion (M : ℝ) : Set (Coord 19) := {x | x ∈ openCylinder ∧ ∀ i, ‖cartVertices x i‖ ≤ M}

def oneEscape (R M : ℝ) (i : Fin 4) : Set (Coord 19) :=
  {x | x ∈ openCylinder ∧ M < ‖cartVertices x i‖ ∧ ∀ k ≠ i, ‖cartVertices x k‖ ≤ R}

theorem measurable_boundedRegion (M : ℝ) : MeasurableSet (boundedRegion M) := by
  change MeasurableSet (openCylinder ∩ {x : Coord 19 | ∀ i, ‖cartVertices x i‖ ≤ M})
  apply MeasurableSet.inter measurable_openCylinder
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (smooth_cartVertex j).continuous.measurable.norm measurable_const

theorem measurable_oneEscape (R M : ℝ) (i : Fin 4) : MeasurableSet (oneEscape R M i) := by
  change MeasurableSet (openCylinder ∩ ({x : Coord 19 | M < ‖cartVertices x i‖} ∩ {x : Coord 19 | ∀ k ≠ i, ‖cartVertices x k‖ ≤ R}))
  apply MeasurableSet.inter measurable_openCylinder
  apply MeasurableSet.inter (measurableSet_lt measurable_const (smooth_cartVertex i).continuous.measurable.norm)
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  by_cases h : k = i
  · simp [h]
  · simpa [h] using (measurableSet_le (smooth_cartVertex k).continuous.measurable.norm (measurable_const (a := R)))

theorem weight_eq_cylinder_product (m : ℕ) {x : Coord 19} (hx : x ∈ openCylinder) :
    weight m (cartVertices x) = ∏ k, Real.smoothTransition (m + Real.log (cylinderScale k x)) := by
  let e : Scale ≃ Fin 10 := finSumFinEquiv
  calc
    _ = ∏ j : Scale, Real.smoothTransition (m + Real.log (cylinderScale (e j) x)) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [radialCut, ite_eq_left (scale_pos (v := cartVertices x) hx.2.2 j)]
      have he : scale (cartVertices x) j = cylinderScale (e j) x := by
        cases j with
        | inl i =>
          change scale (cartVertices x) (.inl i) = cylinderScale (Fin.castAdd 4 i) x
          simp only [cylinderScale, Fin.addCases_left]
          rfl
        | inr i =>
          change scale (cartVertices x) (.inr i) = cylinderScale (Fin.natAdd 6 i) x
          simp only [cylinderScale, Fin.addCases_right]
          rfl
      rw [he]
    _ = _ := e.prod_comp (fun k : Fin 10 ↦ Real.smoothTransition ((m : ℝ) + Real.log (cylinderScale k x)))

private def scaledForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    (c : ℝ) (A : P [⋀^Fin n]→L[ℝ] ℝ) : P [⋀^Fin n]→L[ℝ] ℝ := c • A

private theorem weightedGraph_scaled {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (param : P → ℝ × Base) (v : P → Fin 4 → E) (x : P) :
    weightedGraph m A param v x = scaledForm (weight m (v x)) (cylinderGraphForm A (graphEdge param v) x) :=
  weightedGraph_eq m A param v x

private theorem integral_error_on_model {n : ℕ} (D : Set (Coord (n+1)))
    (A B : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (χ : ℕ → Coord (n+1) → ℝ) (m : ℕ)
    (he : ∀ y, B y = scaledForm (χ m y) (A y)) :
    (∫ x in D, |extDeriv B x coordinateFrame|) = integralCutoffError D A χ m := by
  rw [funext he]
  rfl

theorem integral_cutoffError_eq (A : ThreeForm (ℝ × PolarChart)) (D : Set (Coord 19)) (m : ℕ) :
    (∫ x in D, |cutoffError m A x|) =
    integralCutoffError (n := 18) D (cylinderGraphForm A cylinderEdge) (fun l y ↦ weight l (cartVertices y)) m := by
  have he : cylinderEdge = graphEdge cartParam cartVertices := rfl
  rw [he]
  exact integral_error_on_model (n := 18) D (cylinderGraphForm A (graphEdge cartParam cartVertices))
    (weightedGraph m A cartParam cartVertices) (fun l y ↦ weight l (cartVertices y)) m
    (weightedGraph_scaled m A cartParam cartVertices)

private abbrev ChartIndex := (ℝ × ℝ) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 3)

private def boundedImage (D : ℝ × ℝ → ℝ) (j : ChartIndex) :=
  cylinderChart j.1.1 j.2.1 j.2.2 '' openBox (cylinderLower (D j.1)) (cylinderUpper (D j.1))

private theorem boundedImage_measurable (D : ℝ × ℝ → ℝ) (j : ChartIndex) : MeasurableSet (boundedImage D j) := by
  have ho : IsOpen (openBox (cylinderLower (D j.1)) (cylinderUpper (D j.1))) := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  exact ho.measurableSet.image_of_continuousOn_injOn (smooth_cylinderChart ..).continuous.continuousOn
    ((cylinderChart_inj ..).mono fun _ hx ↦ openBox_positive (cylinderLower_slot _) hx)

private theorem boundedImage_subset (D : ℝ × ℝ → ℝ) (j : ChartIndex) : boundedImage D j ⊆ cylinderConfigurations :=
  image_subset_iff.mpr fun _ hx ↦ openCylinder_subset_configurations (cylinderChart_open hx)

private theorem boundedImage_limit (η : Extension H u v) (D : ℝ × ℝ → ℝ) (hD : ∀ s, 1 < D s) (j : ChartIndex) :
    Tendsto (fun m ↦ ∫ x in boundedImage D j, |cutoffError m η.form x|) atTop (𝓝 0) := by
  have h := cutoff_error_bounded_chart η j.1.1 j.2.1 j.2.2 (zero_lt_one.trans (hD j.1))
    (fun m x ↦ weight m (cartVertices x))
    (fun m x _ ↦ (smoothAt_weight m (v := cartVertices) (x := x) (fun j ↦ (smooth_cartVertex j).contDiffAt)).differentiableAt (by simp))
    (fun m _ hx ↦ weight_eq_cylinder_product m hx)
  exact h.congr fun m ↦ (integral_cutoffError_eq η.form (boundedImage D j) m).symm

/-- All bounded collision configurations contribute a vanishing absolute error. -/
theorem boundedRegion_limit (η : Extension H u v) (M : ℝ) :
    Tendsto (fun m ↦ ∫ x in boundedRegion M, |cutoffError m η.form x|) atTop (𝓝 0) := by
  classical
  obtain ⟨charts, hcharts⟩ := bounded_cylinder_cover
  obtain ⟨D, hD, hcover⟩ := hcharts M
  let T : Finset ChartIndex := charts ×ˢ Finset.univ
  apply SectorCutoffIntegration.tendsto_abs_of_finite_cover T (measurable_boundedRegion M) (boundedImage D)
    (fun j _ ↦ boundedImage_measurable D j) _ (fun m j _ ↦ (error_integrableOn η m).mono_set (boundedImage_subset D j))
    (fun j _ ↦ boundedImage_limit η D hD j)
  apply Eventually.of_forall
  intro x hx
  obtain ⟨s, hs, π, ρ, h⟩ := hcover x hx.1 hx.2
  exact ⟨(s,π,ρ), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, h⟩

/-- Decay on the four one-vertex ends suffices for comparison of propagators. -/
theorem cylinderStokes_of_one_escape (η : Extension H u v)
    (hend : ∀ R > (1 : ℝ), ∃ M ≥ R, ∀ i,
      Tendsto (fun m ↦ ∫ x in oneEscape R M i, |cutoffError m η.form x|) atTop (𝓝 0)) :
    u.integral = v.integral := by
  classical
  obtain ⟨R, hR, hz⟩ := cutoffError_zero_two_outside η
  obtain ⟨M, hM, hlim⟩ := hend R hR
  let D : Option (Fin 4) → Set (Coord 19) := fun j ↦ j.elim (boundedRegion M) (oneEscape R M)
  apply cylinderStokes_of_chart_errors η (integrableOn_configurations u) (integrableOn_configurations v) Finset.univ D
  · intro j _
    cases j with
    | none => exact measurable_boundedRegion M
    | some i => exact measurable_oneEscape R M i
  · intro j _ x hx
    cases j with
    | none => exact openCylinder_subset_configurations hx.1
    | some i => exact openCylinder_subset_configurations hx.1
  · intro m
    filter_upwards [ae_openCylinder] with x hopen
    intro hx hn
    by_cases hb : ∀ i, ‖cartVertices x i‖ ≤ M
    · exact ⟨none, Finset.mem_univ _, hopen hx, hb⟩
    · push Not at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨some i, Finset.mem_univ _, hopen hx, hi, ?_⟩
      intro k hk
      by_contra! hlarge
      exact hn (hz x hx k i hk hlarge (hM.trans_lt hi) m)
  · intro j _
    cases j with
    | none => exact boundedRegion_limit η M
    | some i => exact hlim i

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
