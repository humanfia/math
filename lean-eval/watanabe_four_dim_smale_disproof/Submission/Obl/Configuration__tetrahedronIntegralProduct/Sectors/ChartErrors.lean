import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarAgreement
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarWeights
import Submission.Obl.Configuration__tetrahedronIntegralProduct.GlobalComparison
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Subimage

/-! # Error estimates for the Cartesian cutoff on bounded and unbounded charts -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open WeightedStokes CylinderSector Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section
variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

theorem cartWeight_differentiable (m : ℕ) (x : Coord 19) :
    DifferentiableAt ℝ (fun y ↦ weight m (cartVertices y)) x :=
  (smoothAt_weight m (v := cartVertices) (x := x) (fun j ↦ (smooth_cartVertex j).contDiffAt)).differentiableAt (by simp)

theorem cart_graphEdge : graphEdge cartParam cartVertices = cylinderEdge := rfl

private theorem closed_on_chart (w : Extension H u v) {x : Coord 19} (hx : x ∈ cylinderConfigurations) :
    DifferentiableAt ℝ (cylinderGraphForm w.form cylinderEdge) x ∧ extDeriv (cylinderGraphForm w.form cylinderEdge) x = 0 := by
  rw [← cart_graphEdge]
  exact cartesianGraph_closed w hx

private theorem far_error_aux (c : FarSector) (w : Extension H u v) {R : ℝ} (hR : 1 < R)
    (hr : ExteriorBeyond H w R) (D : ℝ)
    (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ) (hA : A = cylinderGraphForm w.form cylinderEdge) :
    Tendsto (integralCutoffError (c.decode '' c.chartOpen H R D) A (fun m y ↦ weight m (cartVertices y)))
      atTop (𝓝 0) := by
  let χ (m : ℕ) (y : Coord 19) := weight m (cartVertices y)
  have hv {x : Coord 19} (hx : x ∈ Icc (cylinderLower D) (cylinderUpper D)) : c.sector.valid x :=
    coordinateSector_valid _ _ _ hx
  have hem (m : ℕ) : EqOn (fun y ↦ ∏ z : Scale, logCut m (c.endSlots z) (c.endUnit z) y)
      (χ m ∘ c.decode) (c.chartOpen H R D) := fun _ hx ↦ c.endWeight_eq H m hx
  have hlim := cutoff_error_on_subimage (n := 18) Finset.univ c.endSlots
    (a := cylinderLower D) (b := cylinderUpper D) (fun j _ l hl ↦ c.endSlots_lower D j hl)
    c.endUnit (fun j _ _ hx ↦ (c.smoothAt_endUnit j (hv hx)).of_le (by simp))
    (c.isOpen_chartOpen H R D).measurableSet (fun _ hx ↦ hx.1)
    c.decode (fun _ hx ↦ c.smoothAt_decode (c.valid_box hx.1) (c.positive_box hx.1))
    ((c.injOn_decode D).mono (fun _ hx ↦ hx.1))
    (A := A) (B := c.endGraph H w.form)
    (fun _ hx ↦ hA.symm ▸ closed_on_chart w (c.image_subset H R D (mem_image_of_mem _ hx)))
    (fun _ hx ↦ (c.smoothAt_endGraph H w (hv hx)).of_le (by simp))
    (fun _ hx ↦ hA.symm ▸ c.endGraph_eq_pull H w hR hr hx)
    (fun j _ l hl _ hx hz ↦ c.normal_zero_slots H w.form j hl (hv hx) hz)
    χ (fun m x _ ↦ cartWeight_differentiable m (c.decode x))
    (fun m _ hx ↦ ((hem m).eventuallyEq_of_mem ((c.isOpen_chartOpen H R D).mem_nhds hx)).fderiv_eq)
  exact hlim

theorem far_error_limit (c : FarSector) (w : Extension H u v) {R : ℝ} (hR : 1 < R)
    (hr : ExteriorBeyond H w R) (D : ℝ) :
    Tendsto (fun m ↦ ∫ x in c.decode '' c.chartOpen H R D, |cutoffError m w.form x|) atTop (𝓝 0) := by
  exact (far_error_aux c w hR hr D _ rfl).congr fun m ↦
    (integral_cutoffError_eq w.form (c.decode '' c.chartOpen H R D) m).symm

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
