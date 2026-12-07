import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PhysicalBoxes
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularGraph

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PhysicalEnds.lean. -/

/-!
# The two time faces in Euclidean configuration coordinates

The positively ordered basis on either end inserts a zero time component
into each spatial basis vector. Passing from Cartesian coordinates to the
Euclidean norm on the eighteen remaining coordinates preserves volume.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Function Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

private def packDerivative : Total →L[ℝ] Coord 19 :=
  ContinuousLinearMap.pi (Fin.cons (α := fun _ ↦ Total →L[ℝ] ℝ) 0 (PiLp.proj 2 (fun _ : Fin 18 ↦ ℝ)))

private theorem hasFDerivAt_pack (b : ℝ) (z : Total) : HasFDerivAt (cylinderPack b) packDerivative z := by
  apply hasFDerivAt_pi.mpr
  intro j
  cases j using Fin.cases with
  | zero => exact hasFDerivAt_const b z
  | succ j => exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 18 ↦ ℝ) j).hasFDerivAt

private theorem packDerivative_basis (i : Fin 18) :
    packDerivative (EuclideanSpace.basisFun (Fin 18) ℝ i) = coordinateFrame i.succ := by
  funext j
  cases j using Fin.cases with
  | zero => simp [packDerivative,coordinateFrame]
  | succ j =>
    change (EuclideanSpace.basisFun (Fin 18) ℝ i) j = (Pi.single i.succ 1 : Coord 19) j.succ
    simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply,Pi.single_apply]

private theorem pull_values {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {A : Prism.Form Y k} {B : Prism.Form X k} {f : X → Y} {x : X}
    {u : Fin k → X} {v : Fin k → Y} (h : Prism.pull f A x = B x) (hV : fderiv ℝ f x ∘ u = v) :
    A (f x) v = B x u := by
  rw [← hV]
  exact congrArg (fun C : X [⋀^Fin k]→L[ℝ] ℝ ↦ C u) h

private theorem graph_pull_values {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : ThreeForm (ℝ × PolarChart)) (j : Fin 6 → Y → ℝ × PairChart)
    (g : Fin 6 → X → ℝ × PairChart) {f : X → Y} {x : X} (hf : DifferentiableAt ℝ f x)
    (hj : ∀ e, DifferentiableAt ℝ (j e) (f x)) (hcomp : (fun e ↦ j e ∘ f) = g)
    (u : Fin 18 → X) (v : Fin 18 → Y) (hV : fderiv ℝ f x ∘ u = v) :
    cylinderGraphForm A j (f x) v = cylinderGraphForm A g x u := by
  apply pull_values (k := 18) (A := cylinderGraphForm A j) (B := cylinderGraphForm A g) (x := x) (f := f) _ hV
  exact (AngularGraph.pull_graph A hf hj).trans (congrArg (fun k ↦ cylinderGraphForm A k x) hcomp)

private theorem pack_basis_frame (b : ℝ) (z : Total) :
    (fderiv ℝ (cylinderPack b) z) ∘ (EuclideanSpace.basisFun (Fin 18) ℝ) = (0 : Fin 19).removeNth coordinateFrame := by
  rw [(hasFDerivAt_pack b z).fderiv]
  funext i
  simpa only [Function.comp_apply,Fin.removeNth,Fin.zero_succAbove] using packDerivative_basis i

theorem time_face_value {A : ThreeForm (ℝ × PolarChart)} {B : ThreeForm PolarChart} {b : ℝ}
    (ht : EndTrace A b B) {z : Total} (hz : z ∈ configurations) :
    cylinderGraphForm A cylinderEdge (cylinderPack b z) ((0 : Fin 19).removeNth coordinateFrame) = density B z := by
  have he : (fun e ↦ cylinderEdge e ∘ cylinderPack b) = (fun e y ↦ (b,edgeProjection e y)) := by
    funext e y
    simp [cylinderEdge]
  have h := graph_pull_values A cylinderEdge (fun e y ↦ (b,edgeProjection e y)) (hasFDerivAt_pack b z).differentiableAt
    (fun e ↦ (smooth_cylinderEdge e).differentiable (by simp) _) he (EuclideanSpace.basisFun (Fin 18) ℝ)
    ((0 : Fin 19).removeNth coordinateFrame) (pack_basis_frame b z)
  exact h.trans (cylinder_end_density ht hz)

private theorem insert_time (b : ℝ) (y : Coord 18) :
    (0 : Fin 19).insertNth b y = cylinderPack b (WithLp.toLp 2 y) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [cylinderPack]
  | succ i =>
    change Fin.insertNth (α := fun _ : Fin 19 ↦ ℝ) 0 b y i.succ = y i
    simpa only [Fin.zero_succAbove] using (Fin.insertNth_apply_succAbove (α := fun _ : Fin 19 ↦ ℝ) 0 b y i)

private theorem physical_time_integral (b : ℝ) (hb : b ∈ Icc 0 1) (m : ℕ) (f : Coord 19 → ℝ) (g : Total → ℝ)
    (hagree : ∀ z ∈ configurations, f (cylinderPack b z) = g z) :
    (∫ y in Icc (physicalLower m ∘ (0 : Fin 19).succAbove) (physicalUpper m ∘ (0 : Fin 19).succAbove),
      physicalWeight m ((0 : Fin 19).insertNth b y) * f ((0 : Fin 19).insertNth b y)) =
      ∫ z in configurations, physicalWeight m (cylinderPack b z) * g z := by
  let lo := physicalLower m
  let hi := physicalUpper m
  let S : Set (Coord 18) := Icc (lo ∘ (0 : Fin 19).succAbove) (hi ∘ (0 : Fin 19).succAbove)
  let z (y : Coord 18) := WithLp.toLp 2 y
  let x (y : Coord 18) := cylinderPack b (z y)
  let F (y : Coord 18) := physicalWeight m (x y) * f (x y)
  let G (v : Total) := physicalWeight m (cylinderPack b v) * g v
  have hxy (y : Coord 18) : (0 : Fin 19).insertNth b y = x y := insert_time b y
  have hc : b ∈ Icc (lo 0) (hi 0) := hb
  have he (y : Coord 18) : S.indicator F y = configurations.indicator G (z y) := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      have hx : x y ∈ Icc lo hi := by rw [← hxy]; exact Fin.insertNth_mem_Icc.mpr ⟨hc,hy⟩
      have hslab := physicalBox_subset m hx
      have hb' : parameter (z y) ∈ square := by simpa only [x,cylinderSpace_pack] using hslab.2
      by_cases hconf : z y ∈ configurations
      · rw [indicator_of_mem hconf]
        exact congrArg (physicalWeight m (x y) * ·) (hagree _ hconf)
      · rw [indicator_of_notMem hconf]
        have hsep : ¬ Injective (vertex (cylinderSpace (x y))) := by
          simp only [x,cylinderSpace_pack]
          exact fun h ↦ hconf ⟨hb',h⟩
        exact mul_eq_zero_of_left ((weight_zero_near_collision m hsep).self_of_nhds) _
    · rw [indicator_of_notMem hy]
      by_cases hconf : z y ∈ configurations
      · rw [indicator_of_mem hconf]
        have hzero : physicalWeight m (x y) = 0 := by
          by_contra hn
          have hx := weight_mem_physicalBox m (show x y ∈ cylinderSlab from ⟨hb,by simpa only [x,cylinderSpace_pack] using hconf.1⟩) hn
          rw [← hxy y] at hx
          exact hy (Fin.insertNth_mem_Icc.mp hx).2
        exact (mul_eq_zero_of_left hzero _).symm
      · exact (indicator_of_notMem hconf G).symm
  simp only [hxy]
  change (∫ y in S, F y) = _
  rw [← integral_indicator measurableSet_Icc,← integral_indicator Submission.Lib.TetrahedronLocalization.measurableSet_configurations]
  exact (integral_congr_ae (Eventually.of_forall he)).trans
    ((PiLp.volume_preserving_toLp (Fin 18)).integral_comp (MeasurableEquiv.toLp 2 (Coord 18)).measurableEmbedding _)

private theorem weighted_faceIntegral {n : ℕ} (lo hi : Coord (n+1)) (u : Coord (n+1) → ℝ)
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (i : Fin (n+1)) (b : ℝ) :
    faceIntegral lo hi (weightedField u A) i b =
      ∫ y in Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove), u (i.insertNth b y) * A (i.insertNth b y) (i.removeNth coordinateFrame) := rfl

private theorem time_faceIntegral_of_values (A : Submission.Lib.OrderedGapStokes.Field) (g : Total → ℝ) {b : ℝ}
    (hb : b ∈ Icc 0 1) (m : ℕ)
    (h : ∀ z ∈ configurations, A (cylinderPack b z) ((0 : Fin 19).removeNth coordinateFrame) = g z) :
    faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) A) 0 b =
      ∫ z in configurations, physicalWeight m (cylinderPack b z) * g z :=
  (weighted_faceIntegral (n := 18) (physicalLower m) (physicalUpper m) (physicalWeight m) A 0 b).trans
    (physical_time_integral b hb m (fun x ↦ A x ((0 : Fin 19).removeNth coordinateFrame)) g h)

theorem time_faceIntegral_eq {A : ThreeForm (ℝ × PolarChart)} {B : ThreeForm PolarChart} {b : ℝ} (hb : b ∈ Icc 0 1)
    (ht : EndTrace A b B) (m : ℕ) : faceIntegral (physicalLower m) (physicalUpper m)
      (weightedField (n := 18) (physicalWeight m) (cylinderGraphForm A cylinderEdge)) 0 b =
      ∫ z in configurations, physicalWeight m (cylinderPack b z) * density B z :=
  time_faceIntegral_of_values (cylinderGraphForm A cylinderEdge) (density B) hb m (fun _ hz ↦ time_face_value ht hz)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
