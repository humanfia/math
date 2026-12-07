import Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes.Faces

/-!
# The two end faces in the coordinate box

The area measure on the end agrees with the Euclidean volume in the
definition of the propagator integral. Configurations outside the cutoff box
and configurations on diagonals contribute zero.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

open Submission.Lib
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Submission.Lib.CubicalGraphStokes Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
noncomputable section

def endCoord : Coord 18 ≃L[ℝ] Total := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 18 ↦ ℝ).symm

private theorem endCoord_frame (j : Fin 18) :
    endCoord (coordinateFrame j) = EuclideanSpace.basisFun (Fin 18) ℝ j := by
  ext k
  simp [endCoord, coordinateFrame, EuclideanSpace.basisFun_apply]

private theorem end_param (c : ℝ) :
    cartParam ∘ faceMap 0 c =
      (fun z : Total ↦ (c, parameter z)) ∘ endCoord := by
  funext y
  rw [Function.comp_apply, Function.comp_apply, faceMap, Fin.insertNth_zero']
  rfl

private theorem end_vertices (c : ℝ) :
    cartVertices ∘ faceMap 0 c = vertex ∘ endCoord := by
  funext y
  dsimp only [Function.comp_apply, cartVertices, faceMap]
  apply congrArg vertex
  ext j
  simp [cartTail, endCoord, Fin.insertNth_zero', Function.comp_def]

def endBox (R : ℝ) : Set (Coord 18) :=
  Icc (lowerBound R ∘ (0 : Fin 19).succAbove) (upperBound R ∘ (0 : Fin 19).succAbove)

private theorem mem_endBox_square {R : ℝ} {x : Coord 18} (hx : x ∈ endBox R) :
    parameter (endCoord x) ∈ square := by
  have h (i : Fin 18) (hi : i.val + 1 < 3) : x i ∈ Icc 0 1 :=
    ⟨by simpa [Function.comp_apply, lowerBound, Fin.zero_succAbove, hi] using hx.1 i,
     by simpa [Function.comp_apply, upperBound, Fin.zero_succAbove, hi] using hx.2 i⟩
  exact ⟨h 0 (by decide), h 1 (by decide)⟩

private theorem end_norm_bound (x : Coord 18) (i : Fin 18) (hi : 2 ≤ i.val) :
    ∃ j, |x i| ≤ ‖vertex (endCoord x) j‖ := by
  let z : Coord 19 := (0 : Fin 19).insertNth 0 x
  obtain ⟨j, hj⟩ := bound_by_vertex z i.succ (by simp [Fin.val_succ]; omega)
  have he := congrFun (end_vertices 0) x
  change cartVertices z = vertex (endCoord x) at he
  rw [he] at hj
  exact ⟨j, by simpa [z, Fin.insertNth_zero'] using hj⟩

private theorem endBox_of_bounds {R : ℝ} {x : Coord 18} (hx : parameter (endCoord x) ∈ square)
    (hb : ∀ j, ‖vertex (endCoord x) j‖ ≤ R) : x ∈ endBox R := by
  have h (i : Fin 18) : lowerBound R i.succ ≤ x i ∧ x i ≤ upperBound R i.succ := by
    by_cases hi : i.val < 2
    · have he : i = 0 ∨ i = 1 := by omega
      rcases he with rfl | rfl
      · simpa [lowerBound, upperBound, Fin.val_succ] using (show x 0 ∈ Icc 0 1 from hx.1)
      · simpa [lowerBound, upperBound, Fin.val_succ] using (show x 1 ∈ Icc 0 1 from hx.2)
    · obtain ⟨j, hj⟩ := end_norm_bound x i (le_of_not_gt hi)
      have hh := abs_le.mp (hj.trans (hb j))
      simpa [lowerBound, upperBound, Fin.val_succ, show ¬(i.val + 1 < 3) by omega] using hh
  exact ⟨fun i ↦ by simpa [Fin.zero_succAbove] using (h i).1, fun i ↦ by simpa [Fin.zero_succAbove] using (h i).2⟩

private theorem end_weight_zero_on_collision (m : ℕ) {z : Total} (h : ¬Function.Injective (vertex z)) :
    weight m (vertex z) = 0 :=
  (weight_zero_near_collision m (fun j ↦ (by unfold vertex; fun_prop : Continuous (fun q : Total ↦ vertex q j)).continuousAt) h).eq_of_nhds

/-- Extending the weighted density from the truncated end face to the complete
configuration space gives the same integral. -/
theorem integral_endBox (m : ℕ) {R : ℝ} (hR : Real.exp (m : ℝ) ≤ R) (f : Total → ℝ) :
    (∫ x in endBox R, weight m (vertex (endCoord x)) * f (endCoord x)) =
      ∫ z in configurations, weight m (vertex z) * f z := by
  let D := (fun x : Coord 18 ↦ parameter (endCoord x)) ⁻¹' square
  let C := (endCoord : Coord 18 → Total) ⁻¹' configurations
  let F (x : Coord 18) := weight m (vertex (endCoord x)) * f (endCoord x)
  have hD : MeasurableSet D :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage (by unfold parameter; fun_prop)
  have e₁ : (∫ x in D, F x) = ∫ x in endBox R, F x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD (fun _ hx ↦ mem_endBox_square hx)
    rintro x ⟨hx, hxb⟩
    have hj : ∃ j, R < ‖vertex (endCoord x) j‖ := by
      by_contra! hh
      exact hxb (endBox_of_bounds hx hh)
    obtain ⟨j,hj⟩ := hj
    simp [F, weight_zero_at_infinity m (hR.trans hj.le)]
  have e₂ : (∫ x in D, F x) = ∫ x in C, F x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD (s := C) (fun _ hx ↦ hx.1)
    rintro x ⟨hx, hxc⟩
    have hj : ¬ Function.Injective (vertex (endCoord x)) := fun h ↦ hxc ⟨hx,h⟩
    simp [F, end_weight_zero_on_collision m hj]
  calc
    _ = ∫ x in C, F x := e₁.symm.trans e₂
    _ = _ := (PiLp.volume_preserving_toLp (Fin 18)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Coord 18)).measurableEmbedding (fun z ↦ weight m (vertex z) * f z) configurations

private theorem graph_value_congr {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) {p q : P → ℝ × Base} {v w : P → Fin 4 → E}
    (hp : p = q) (hv : v = w) (x : P) (t : Fin 18 → P) :
    formValue (weightedGraph m A p v x) t = formValue (weightedGraph m A q w x) t := by
  rw [hp, hv]

private theorem zero_weight_value {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} (A : ThreeForm (ℝ × PolarChart)) (p : P → ℝ × Base) {v : P → Fin 4 → E} {x : P}
    (h : weight m (v x) = 0) (t : Fin 18 → P) : formValue (weightedGraph m A p v x) t = 0 := by
  unfold formValue
  rw [weightedGraph_eq, h, zero_smul]
  rfl

private theorem basis_end_value {A : ThreeForm (ℝ × PolarChart)} {c : ℝ} {B : ThreeForm PolarChart}
    (ht : EndTrace A c B) (m : ℕ) (z : Total) (hz : parameter z ∈ square) :
    formValue (weightedGraph m A (fun y ↦ (c, parameter y)) vertex z) (EuclideanSpace.basisFun (Fin 18) ℝ) =
      weight m (vertex z) * density B z := by
  by_cases hi : Function.Injective (vertex z)
  · exact weightedGraph_end ht m ⟨hz, hi⟩
  · have he := end_weight_zero_on_collision m hi
    exact (zero_weight_value A _ he _).trans ((congrArg (fun r : ℝ ↦ r * density B z) he).trans (zero_mul _)).symm

private theorem reparam_end_value (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (c : ℝ) (x : Coord 18) :
    formValue (weightedGraph m A (fun z : Total ↦ (c, parameter z)) vertex (endCoord x)) (EuclideanSpace.basisFun (Fin 18) ℝ) =
      formValue (weightedGraph m A ((fun z : Total ↦ (c, parameter z)) ∘ endCoord) (vertex ∘ endCoord) x) coordinateFrame := by
  unfold formValue
  apply eval_frame_of_comp (L := fderiv ℝ (endCoord : Coord 18 → Total) x)
  · intro j
    rw [show fderiv ℝ (endCoord : Coord 18 → Total) x = endCoord.toContinuousLinearMap from endCoord.hasFDerivAt.fderiv]
    exact endCoord_frame j
  · exact weightedGraph_comp m A (endCoord : Coord 18 → Total) (param := fun z ↦ (c, parameter z))
      (v := vertex) (x := x) endCoord.differentiableAt (by unfold parameter; fun_prop)
      (fun j ↦ (by unfold vertex; fun_prop : ContDiff ℝ ∞ (fun y : Total ↦ vertex y j)).differentiable (by simp) _)

/-- The two homotopy faces carry the original weighted propagator integrals. -/
theorem end_face_integral {A : ThreeForm (ℝ × PolarChart)} {c : ℝ} {B : ThreeForm PolarChart}
    (ht : EndTrace A c B) (m : ℕ) {R : ℝ} (hR : Real.exp (m : ℝ) ≤ R) :
    faceIntegral (lowerBound R) (upperBound R) (weightedGraph m A cartParam cartVertices) 0 c =
      ∫ z in configurations, weight m (vertex z) * density B z := by
  rw [← integral_endBox m hR]
  apply faceIntegral_of_values
  intro x hx
  have he := graph_value_congr m A (end_param c) (end_vertices c) x coordinateFrame
  have ht' := basis_end_value ht m (endCoord x) (mem_endBox_square hx)
  exact (face_graph m A 0 c x).trans (he.trans ((reparam_end_value m A c x).symm.trans ht'))

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
