import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeCover
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ExteriorCylinder

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CutoffLimit.lean. -/

/-!
# The Cartesian cutoff error tends to zero on all cylinder configurations

Finite collision sectors control the bounded region. One-point-end sectors
control its unbounded complement wherever the graph is nonzero. Each
global error is absolutely integrable and the covers may overlap.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux Submission.Lib.SectorCutoffIntegration
open Set Function Filter Topology MeasureTheory CylinderSector
open scoped ContDiff

noncomputable section

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

def ZeroAtTwoExteriorVertices (A : ThreeForm (ℝ × PolarChart)) (R : ℝ) : Prop :=
  ∀ {x : Coord 19}, x ∈ closedCylinder → ∀ {i j : Fin 4}, i ≠ j →
    R < ‖cylinderVertex i x‖ → R < ‖cylinderVertex j x‖ → cylinderGraphForm A cylinderEdge x = 0

def ErrorSupportCover (A : ThreeForm (ℝ × PolarChart)) (χ : ℕ → Coord 19 → ℝ) : Prop :=
  ∃ T : Finset (Set (Coord 19)), (∀ S ∈ T, cylinderImageEstimate A χ S) ∧
    ∀ (m : ℕ) x, x ∈ openCylinder → cutoffErrorDensity (n := 18) (cylinderGraphForm A cylinderEdge) χ m x ≠ 0 →
      ∃ S ∈ T, x ∈ S

/-- A single finite cover of the support of every cutoff-error density,
with the estimate on each member in the original time-first coordinates. -/
theorem errorSupportCover_of_sectors {A : ThreeForm (ℝ × PolarChart)} (hA : FiniteSectorConditions A)
    {R : ℝ} (hext : HasEscapeExtensions H A R) (hz : ZeroAtTwoExteriorVertices A R)
    {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) : ErrorSupportCover A χ := by
  classical
  obtain ⟨M,V,_,hV,hfar⟩ := escape_image_family_of_extensions hA.regular hA.closed hχ hext
  obtain ⟨U,hU,hbounded⟩ := bounded_image_family_of_traces hA hχ (max R M)
  refine ⟨U ∪ V,fun S hS ↦ (Finset.mem_union.mp hS).elim (hU S) (hV S),?_⟩
  intro m x hx hn
  by_cases hb : ∀ i, ‖vertex (cylinderSpace x) i‖ ≤ max R M
  · obtain ⟨S,hS,hs⟩ := hbounded x hx hb
    exact ⟨S,Finset.mem_union_left _ hS,hs⟩
  · push Not at hb
    obtain ⟨f,hf⟩ := hb
    have hnear (k : Fin 4) (hk : k ≠ f) : ‖vertex (cylinderSpace x) k‖ ≤ R := by
      by_contra! hh
      have hc := closed_cylinderGraph_of_regular hA.regular hA.closed (openCylinder_subset hx)
      exact hn (cutoffErrorDensity_zero (n := 18) (A := cylinderGraphForm A cylinderEdge)
        (hχ.differentiable m x hx) hc.1 hc.2 (hz (openCylinder_subset hx) hk hh ((le_max_left R M).trans_lt hf)))
    obtain ⟨S,hS,hs⟩ := hfar x hx f ((le_max_right R M).trans_lt hf) hnear
    exact ⟨S,Finset.mem_union_right _ hS,hs⟩

theorem cylinder_error_support_cover (w : Extension H u v) {χ : ℕ → Coord 19 → ℝ}
    (hχ : CylinderCutoffSpec χ) : ∃ T : Finset (Set (Coord 19)), (∀ S ∈ T, cylinderImageEstimate w.form χ S) ∧
      ∀ (m : ℕ) x, x ∈ openCylinder → cutoffErrorDensity (n := 18) (cylinderGraphForm w.form cylinderEdge) χ m x ≠ 0 →
      ∃ S ∈ T, x ∈ S := by
  obtain ⟨R,hR,hext⟩ := w.exterior
  exact errorSupportCover_of_sectors (finiteSectorConditions_of_extension w) (hasEscapeExtensions_of_extension w hR hext)
    (fun hx _ _ h hi hj ↦ cylinderGraph_zero_two_outside w hext hx h hi hj) hχ

private theorem cutoff_limit_from_support {n : ℕ} (G : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (χ : ℕ → Coord (n+1) → ℝ) (D₀ : Set (Coord (n+1))) (hD : MeasurableSet D₀)
    (hI : ∀ m, IntegrableOn (fun x ↦ |cutoffErrorDensity G χ m x|) D₀)
    (T : Finset (Set (Coord (n+1))))
    (hT : ∀ S ∈ T, MeasurableSet S ∧ S ⊆ D₀ ∧ Tendsto (integralCutoffError S G χ) atTop (𝓝 0))
    (hcover : ∀ m x, x ∈ D₀ → cutoffErrorDensity G χ m x ≠ 0 → ∃ S ∈ T, x ∈ S) :
    Tendsto (integralCutoffError D₀ G χ) atTop (𝓝 0) := by
  classical
  let F := cutoffErrorDensity G χ
  let U := ⋃ D ∈ T, D
  let Z := D₀ \ U
  have hZ : MeasurableSet Z := hD.diff (Finset.measurableSet_biUnion _ fun i hi ↦ (hT i hi).1)
  have hzero (m) (x) (hx : x ∈ Z) : F m x = 0 := by
    by_contra hn
    obtain ⟨D,hD,hxD⟩ := hcover m x hx.1 hn
    exact hx.2 (mem_iUnion.mpr ⟨D,mem_iUnion.mpr ⟨hD,hxD⟩⟩)
  have hzlim : Tendsto (fun m ↦ ∫ x in Z, |F m x|) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro m
    symm
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by rw [hzero m x hx,abs_zero])
  have hm (D : Set (Coord (n+1))) (hD : D ∈ insert Z T) : MeasurableSet D ∧ D ⊆ D₀ ∧
      Tendsto (fun m ↦ ∫ x in D, |F m x|) atTop (𝓝 0) := by
    rcases Finset.mem_insert.mp hD with rfl|h
    · exact ⟨hZ,sdiff_subset,hzlim⟩
    · obtain ⟨hms,hinc,hlim⟩ := hT D h
      exact ⟨hms,hinc,hlim⟩
  have hcov (x : Coord (n+1)) (hx : x ∈ D₀) : ∃ D ∈ insert Z T, x ∈ D := by
    by_cases hu : x ∈ U
    · obtain ⟨D,h⟩ := mem_iUnion.mp hu
      obtain ⟨hD,hxD⟩ := mem_iUnion.mp h
      exact ⟨D,Finset.mem_insert_of_mem hD,hxD⟩
    · exact ⟨Z,Finset.mem_insert_self _ _,hx,hu⟩
  exact tendsto_abs_of_finite_cover (μ := volume) (insert Z T) hD id
    (fun D hD ↦ (hm D hD).1) (Eventually.of_forall hcov)
    (f := F) (fun m D hD ↦ (hI m).mono_set (hm D hD).2.1)
    (fun D hD ↦ (hm D hD).2.2)

/-- Absolute convergence to zero of the full weighted Stokes error. -/
theorem cutoff_error_of_cover {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A) (hc : PairFormClosed A)
    {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) (hcover : ErrorSupportCover A χ) :
    Tendsto (integralCutoffError (n := 18) openCylinder (cylinderGraphForm A cylinderEdge) χ) atTop (𝓝 0) := by
  obtain ⟨T,hT,hs⟩ := hcover
  exact cutoff_limit_from_support (cylinderGraphForm A cylinderEdge) χ openCylinder isOpen_openCylinder.measurableSet
    (integrableOn_cutoffErrorDensity_of_regular hA hc hχ) T hT hs


theorem cylinder_cutoff_error_tendsto_zero (w : Extension H u v) {χ : ℕ → Coord 19 → ℝ}
    (hχ : CylinderCutoffSpec χ) : Tendsto (integralCutoffError (n := 18) openCylinder
      (cylinderGraphForm w.form cylinderEdge) χ) atTop (𝓝 0) :=
  cutoff_error_of_cover w.smooth w.closed hχ (cylinder_error_support_cover w hχ)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
