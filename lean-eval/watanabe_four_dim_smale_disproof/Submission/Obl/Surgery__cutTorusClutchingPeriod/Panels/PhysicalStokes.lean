import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PhysicalEnds
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularLimit
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.GraphSideFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PhysicalStokes.lean. -/

/-!
# Stokes comparison for a closed pair form with angular traces

The equality on each growing Cartesian box has two weighted time ends.
The absolute error tends to zero, and dominated convergence gives the
two ordinary endpoint integrals.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux Submission.Lib.OrderedGapStokes
open CylinderSector Set Function Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

private theorem differentiable_weighted {n : ℕ} {G : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    {χ : Coord (n+1) → ℝ} {x : Coord (n+1)} (hχ : DifferentiableAt ℝ χ x) (hG : DifferentiableAt ℝ G x) :
    DifferentiableAt ℝ (weightedField χ G) x := hχ.smul hG

private theorem differentiable_weighted_zero {n : ℕ} (G : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    {χ : Coord (n+1) → ℝ} {x : Coord (n+1)} (hz : χ =ᶠ[𝓝 x] 0) :
    DifferentiableAt ℝ (weightedField χ G) x := by
  apply (differentiableAt_const 0).congr_of_eventuallyEq
  filter_upwards [hz] with y hy
  change χ y • G y = 0
  rw [show χ y = 0 from hy,zero_smul]

theorem weightedGraph_differentiable {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A) (hc : PairFormClosed A)
    (m : ℕ) {x : Coord 19} (hx : x ∈ cylinderSlab) :
    DifferentiableAt ℝ (weightedField (n := 18) (physicalWeight m) (cylinderGraphForm A cylinderEdge)) x := by
  by_cases hs : Injective (vertex (cylinderSpace x))
  · have hr : x ∈ closedCylinder := ⟨hx.1,hx.2,hs⟩
    exact differentiable_weighted (n := 18) (G := cylinderGraphForm A cylinderEdge)
      ((smoothAt_weight m hr).differentiableAt (by simp)) (closed_cylinderGraph_of_regular hA hc hr).1
  · exact differentiable_weighted_zero (n := 18) (cylinderGraphForm A cylinderEdge) (weight_zero_near_collision m hs)

private theorem stokes_two_time_faces {n : ℕ} (lo hi : Coord (n+1)) (hLH : lo ≤ hi)
    (B : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (hd : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ B x)
    (hI : IntegrableOn (fun x ↦ extDeriv B x coordinateFrame) (openBox lo hi))
    (hs : ∀ i ≠ 0, ∀ c, c = lo i ∨ c = hi i → faceIntegral lo hi B i c = 0) :
    faceIntegral lo hi B 0 (hi 0) - faceIntegral lo hi B 0 (lo 0) = ∫ x in openBox lo hi, extDeriv B x coordinateFrame := by
  have h := box_stokes lo hi hLH B (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x ⟨fun i ↦ (hx i trivial).1.le,fun i ↦ (hx i trivial).2.le⟩) hI
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) (fun i _ hi' ↦ by
    rw [hs i hi' _ (Or.inr rfl),hs i hi' _ (Or.inl rfl),sub_self,mul_zero])] at h
  simpa only [Fin.val_zero,pow_zero,one_mul] using h

private theorem weighted_box_difference (G : Field) (hs : ZeroSides G) (m : ℕ)
    (hd : ∀ x ∈ cylinderSlab, DifferentiableAt ℝ (weightedField (n := 18) (physicalWeight m) G) x)
    (hI : IntegrableOn (cutoffErrorDensity (n := 18) G physicalWeight m) openCylinder) :
    faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) G) 0 1 -
      faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) G) 0 0 =
      ∫ x in openBox (physicalLower m) (physicalUpper m), cutoffErrorDensity (n := 18) G physicalWeight m x := by
  have hslab : openBox (physicalLower m) (physicalUpper m) ≤ᵐ[volume] cylinderSlab :=
    Eventually.of_forall (fun _ hx ↦ physicalOpen_subset m hx)
  have hinc := hslab.trans cylinderSlab_ae_openCylinder.subset
  exact stokes_two_time_faces (n := 18) (physicalLower m) (physicalUpper m) (physicalLower_le_upper m)
    (weightedField (n := 18) (physicalWeight m) G) (fun x hx ↦ hd x (physicalBox_subset m hx))
    (hI.mono_set_ae hinc) (fun i h c h' ↦ side_faceIntegral_zero G hs m i h c h')

theorem weighted_stokes_difference {A : ThreeForm (ℝ × PolarChart)} {B C : ThreeForm PolarChart} (hA : PolarFormSmooth A)
    (hc : PairFormClosed A) (hs : ZeroSides (cylinderGraphForm A cylinderEdge))
    (h₀ : EndTrace A 0 B) (h₁ : EndTrace A 1 C) (m : ℕ) :
    (∫ z in configurations, physicalWeight m (cylinderPack 1 z) * density C z) -
      (∫ z in configurations, physicalWeight m (cylinderPack 0 z) * density B z) =
      ∫ x in openBox (physicalLower m) (physicalUpper m),
        cutoffErrorDensity (n := 18) (cylinderGraphForm A cylinderEdge) physicalWeight m x := by
  have h := weighted_box_difference (cylinderGraphForm A cylinderEdge) hs m
    (fun _ hx ↦ weightedGraph_differentiable hA hc m hx) (integrableOn_signedCutoffError_of_regular hA hc physicalWeight_spec m)
  exact ((congrArg₂ (· - ·) (time_faceIntegral_eq (right_mem_Icc.mpr zero_le_one) h₁ m)
    (time_faceIntegral_eq (left_mem_Icc.mpr zero_le_one) h₀ m)).symm).trans h

private theorem tendsto_signed_error {n : ℕ} (D : ℕ → Set (Coord (n+1)))
    (G : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (χ : ℕ → Coord (n+1) → ℝ)
    (hbnd : Tendsto (fun m ↦ integralCutoffError (D m) G χ m) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x in D m, cutoffErrorDensity G χ m x) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ hbnd
  intro m
  rw [Real.norm_eq_abs, integralCutoffError_eq]
  exact abs_integral_le_integral_abs (μ := volume.restrict (D m)) (f := cutoffErrorDensity G χ m)

private theorem eq_of_difference_limit {a b e : ℕ → ℝ} {u v : ℝ}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hab : ∀ m, a m - b m = e m) (he : Tendsto e atTop (𝓝 0)) : u = v :=
  sub_eq_zero.mp (tendsto_nhds_unique ((ha.sub hb).congr hab) he)

theorem integral_ends_equal_of_cutoff_error {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hc : PairFormClosed A) (hs : ZeroSides (cylinderGraphForm A cylinderEdge))
    (hlim : Tendsto (integralCutoffError (n := 18) openCylinder (cylinderGraphForm A cylinderEdge) physicalWeight) atTop (𝓝 0)) {B C : ThreeForm PolarChart} (h₀ : EndTrace A 0 B) (h₁ : EndTrace A 1 C)
    (hIB : IntegrableOn (density B) configurations) (hIC : IntegrableOn (density C) configurations) :
    (∫ z in configurations, density C z) = ∫ z in configurations, density B z := by
  let D (m : ℕ) := openBox (physicalLower m) (physicalUpper m)
  have hbnd := cutoff_error_on_subsets_of_limit hA hc physicalWeight_spec hlim D
    (fun m ↦ Eventually.of_forall fun _ hx ↦ physicalOpen_subset m hx)
  exact eq_of_difference_limit (tendsto_weighted_end (right_mem_Icc.mpr zero_le_one) hIC)
    (tendsto_weighted_end (left_mem_Icc.mpr zero_le_one) hIB)
    (weighted_stokes_difference hA hc hs h₀ h₁)
    (tendsto_signed_error D (cylinderGraphForm A cylinderEdge) physicalWeight hbnd)

theorem integral_ends_equal_of_angular {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (hA : Traces p A K) (hc : PairFormClosed A) {B C : ThreeForm PolarChart} (h₀ : EndTrace A 0 B) (h₁ : EndTrace A 1 C)
    (hIB : IntegrableOn (density B) configurations) (hIC : IntegrableOn (density C) configurations) :
    (∫ z in configurations, density C z) = ∫ z in configurations, density B z :=
  integral_ends_equal_of_cutoff_error hA.smooth hc (GraphSideFlux.zeroSides hA)
    (angular_cutoff_error_tendsto_zero hA hc physicalWeight_spec) h₀ h₁ hIB hIC

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
